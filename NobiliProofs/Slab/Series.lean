module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Instances.ZMultiples

@[expose] public section

/-!
# Smooth series with a compactified parameter

For large absolute index a summand is a summable scalar times a smooth
profile at parameter 1/n. The finitely many exceptional indices need
only be smooth at the point under consideration. The same criterion
applies after taking a derivative. No global majorant is needed.
-/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili.Images

def step (n : ℤ) : ℝ := (n : ℝ)⁻¹
def wt (n : ℤ) : ℝ := (-1 : ℝ)^n * |step n| * step n

theorem step_zero : Tendsto step cofinite (𝓝 0) := by
  have hc : Tendsto (fun n : ℤ => (n : ℝ)) cofinite (Bornology.cobounded ℝ) := by
    rw [Metric.cobounded_eq_cocompact]
    exact Int.tendsto_coe_cofinite
  exact tendsto_inv₀_cobounded.comp hc

theorem weights : Summable (fun n : ℤ => |wt n|) := by
  have p : Summable (fun n : ℤ => 1 / (n : ℝ)^2) := Real.summable_one_div_int_pow.mpr (by decide)
  refine p.congr fun n => ?_
  simp only [wt,abs_mul,abs_neg_one_zpow,abs_abs,one_mul,← sq, sq_abs,step,inv_pow,one_div]

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {p : E} {f : ℤ → E → F}

omit [NormedSpace ℝ E] in
theorem tail {Q : E × ℝ → Prop} (hq : ∀ᶠ y in 𝓝 (p,0), Q y) :
    ∃ U ∈ 𝓝 p, ∀ᶠ n : ℤ in cofinite, ∀ y ∈ U, Q (y,step n) := by
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp hq
  refine ⟨U,hU,?_⟩
  filter_upwards [step_zero.eventually hV] with n hn
  exact fun _ hy => h ⟨hy,hn⟩

structure Profile (f : ℤ → E → F) (p : E) : Prop where
  regular : ∀ n, ContDiffAt ℝ ∞ (f n) p
  pattern : ∃ P : E × ℝ → F, ContDiffAt ℝ ∞ P (p,0) ∧
    ∃ U ∈ 𝓝 p, ∀ᶠ n : ℤ in cofinite, ∀ y ∈ U, f n y = wt n • P (y,step n)

namespace Profile

theorem differential (h : Profile f p) :
    Profile (fun n => fderiv ℝ (f n)) p := by
  obtain ⟨P,hP,U,hU,hf⟩ := h.pattern
  let D (q : E × ℝ) := (fderiv ℝ P q).comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hD : ContDiffAt ℝ ∞ D (p,0) :=
    (hP.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const
  refine ⟨fun n => (h.regular n).fderiv_right (by simp),D,hD,?_⟩
  obtain ⟨V,hV,hc⟩ := tail ((hP.of_le (m := 1) (by simp)).eventually (by simp))
  refine ⟨interior U ∩ V,inter_mem (interior_mem_nhds.mpr hU) hV,?_⟩
  filter_upwards [hf,hc] with n hn hd
  intro y hy
  have he : f n =ᶠ[𝓝 y] fun x => wt n • P (x,step n) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hy.1] with x hx using hn x hx
  have hp : HasFDerivAt (fun x => P (x,step n)) (D (y,step n)) y :=
    ((hd y hy.2).differentiableAt (by simp)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_left y (step n))
  exact ((hp.const_smul (wt n)).congr_of_eventuallyEq he).fderiv

theorem apply_map {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (h : Profile f p) (L : F →L[ℝ] G) : Profile (fun n => L ∘ (f n)) p := by
  obtain ⟨P,hP,U,hU,hf⟩ := h.pattern
  refine ⟨fun n => L.contDiff.contDiffAt.comp p (h.regular n),
    L ∘ P,L.contDiff.contDiffAt.comp _ hP,U,hU,?_⟩
  filter_upwards [hf] with n hn
  intro x hx
  simp only [Function.comp_apply,hn x hx,map_smul]

theorem differentiable (h : Profile f p) :
    ∀ᶠ y in 𝓝 p, ∀ n, DifferentiableAt ℝ (f n) y := by
  obtain ⟨P,hP,U,hU,hf⟩ := h.pattern
  obtain ⟨V,hV,hc⟩ := tail ((hP.of_le (m := 1) (by simp)).eventually (by simp))
  let S := {n : ℤ | ¬ ((∀ y ∈ U, f n y = wt n • P (y,step n)) ∧
    ∀ y ∈ V, ContDiffAt ℝ 1 P (y,step n))}
  have hS : S.Finite := eventually_cofinite.mp (hf.and hc)
  have hsy : ∀ᶠ y in 𝓝 p, ∀ n ∈ S, DifferentiableAt ℝ (f n) y := by
    refine (eventually_all_finite hS).2 fun n _ => ?_
    exact (((h.regular n).of_le (m := 1) (by simp)).eventually (by simp)).mono
      fun _ hx => hx.differentiableAt (by simp)
  filter_upwards [interior_mem_nhds.mpr hU,hV,hsy] with y hy hv hs
  intro n
  by_cases hn : n ∈ S
  · exact hs n hn
  have hh := not_not.mp hn
  have he : f n =ᶠ[𝓝 y] fun x => wt n • P (x,step n) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hy] with x hx using hh.1 x hx
  have hp := ((hh.2 y hv).differentiableAt (by simp)).hasFDerivAt.comp y
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) y (step n))
  exact ((hp.const_smul (wt n)).congr_of_eventuallyEq he).differentiableAt

theorem majorant (h : Profile f p) :
    ∃ u : ℤ → ℝ, Summable u ∧ ∀ᶠ y in 𝓝 p, ∀ n, ‖f n y‖ ≤ u n := by
  classical
  obtain ⟨P,hP,U,hU,hf⟩ := h.pattern
  let B := ‖P (p,0)‖+1
  obtain ⟨V,hV,hb⟩ := tail (hP.continuousAt.norm.eventually
    (gt_mem_nhds (show ‖P (p,0)‖ < B from lt_add_one _)))
  let S := {n : ℤ | ¬ ((∀ y ∈ U, f n y = wt n • P (y,step n)) ∧
    ∀ y ∈ V, ‖P (y,step n)‖ < B)}
  have hS : S.Finite := eventually_cofinite.mp (hf.and hb)
  let u (n : ℤ) := if n ∈ S then ‖f n p‖+1 else |wt n| * B
  have hu : Summable u := by
    refine (weights.mul_right B).congr_cofinite ?_
    filter_upwards [hS.compl_mem_cofinite] with n hn
    exact (ite_eq_right (show n ∉ S from hn)).symm
  have hsy : ∀ᶠ y in 𝓝 p, ∀ n ∈ S, ‖f n y‖ ≤ ‖f n p‖+1 := by
    refine (eventually_all_finite hS).2 fun n _ => ?_
    exact ((h.regular n).continuousAt.norm.eventually (gt_mem_nhds
      (lt_add_one _))).mono fun _ hx => hx.le
  refine ⟨u,hu,?_⟩
  filter_upwards [hU,hV,hsy] with y hy hv hs
  intro n
  by_cases hn : n ∈ S
  · simpa only [u,ite_eq_left hn] using hs n hn
  have hh := not_not.mp hn
  rw [hh.1 y hy, norm_smul,Real.norm_eq_abs]
  simpa only [u,ite_eq_right hn] using
    mul_le_mul_of_nonneg_left (hh.2 y hv).le (abs_nonneg (wt n))

end Profile
end Nobili.Images
