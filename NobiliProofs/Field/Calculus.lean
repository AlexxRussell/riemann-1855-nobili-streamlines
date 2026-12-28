module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Smooth dependence of an integral on parameters

We only use the fundamental theorem and differentiation on a compact
interval. Each derivative has a constant majorant on a smaller tube.
-/

open Filter Topology Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace Nobili.Column

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : E × ℝ → F} {x : E} {l h : ℝ}

def part (f : E × ℝ → F) (p : E × ℝ) : E →L[ℝ] F :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E ℝ)

theorem part_smooth {p : E × ℝ} (hf : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (part f) p :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const

theorem part_deriv {p : E × ℝ} (hf : ContDiffAt ℝ 1 f p) :
    HasFDerivAt (fun y => f (y,p.2)) (part f p) p.1 :=
  (hf.differentiableAt (by simp)).hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem section_cont {g : E × ℝ → F}
    (hs : ∀ t ∈ uIcc l h, ContinuousAt g (x,t)) :
    ContinuousOn (fun t => g (x,t)) (uIcc l h) :=
  fun t ht => ((hs t ht).comp (f := fun z => (x,z)) (continuousAt_const.prodMk
    continuousAt_id)).continuousWithinAt

theorem part_cont {p : E × ℝ} (hf : ContDiffAt ℝ 1 f p) :
    ContinuousAt (part f) p :=
  ((hf.fderiv_right (m := 0) (by simp)).clm_comp
    (contDiffAt_const (c := ContinuousLinearMap.inl ℝ E ℝ))).continuousAt

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem uniform {g : E × ℝ → F} (hc : ∀ t ∈ uIcc l h, ContinuousAt g (x,t)) :
    ∃ B : ℝ, ∀ᶠ y in 𝓝 x, ∀ t ∈ uIcc l h, ‖g (y,t)‖ ≤ B := by
  obtain ⟨B,hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn (section_cont hc)
  refine ⟨B+1,isCompact_uIcc.eventually_forall_of_forall_eventually ?_⟩
  intro t ht
  exact ((hc t ht).norm.eventually (gt_mem_nhds ((hB t ht).trans_lt
    (lt_add_one B)))).mono fun _ hy => (le_of_lt hy)

theorem tube (hf : ∀ t ∈ uIcc l h, ContDiffAt ℝ 1 f (x,t)) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ uIcc l h, ContDiffAt ℝ 1 f (y,t) :=
  isCompact_uIcc.eventually_forall_of_forall_eventually
    (fun t ht => (hf t ht).eventually (by simp))

theorem fixed_deriv (hf : ∀ t ∈ uIcc l h, ContDiffAt ℝ 1 f (x,t)) :
    HasFDerivAt (fun y => ∫ t in l..h, f (y,t)) (∫ t in l..h, part f (x,t)) x := by
  obtain ⟨B,hB⟩ := uniform (fun t ht => part_cont (hf t ht))
  have hf' := tube hf
  have hc := section_cont (fun t ht => (hf t ht).continuousAt)
  have hd := section_cont (fun t ht => part_cont (hf t ht))
  let s := {y | (∀ t ∈ uIcc l h, ContDiffAt ℝ 1 f (y,t)) ∧
    ∀ t ∈ uIcc l h, ‖part f (y,t)‖ ≤ B}
  have hs : s ∈ 𝓝 x := hf'.and hB
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => f (y,t)) (F' := fun y t => part f (y,t))
    (bound := fun _ => B) hs ?_ hc.intervalIntegrable
    (hd.aestronglyMeasurable_of_subset_isCompact isCompact_uIcc measurableSet_uIoc
      uIoc_subset_uIcc) ?_ intervalIntegrable_const ?_
  · filter_upwards [hf'] with y hy
    exact (section_cont (fun t ht => (hy t ht).continuousAt)).aestronglyMeasurable_of_subset_isCompact
      isCompact_uIcc measurableSet_uIoc uIoc_subset_uIcc
  · exact Eventually.of_forall fun t ht y hy => hy.2 t (uIoc_subset_uIcc ht)
  · exact Eventually.of_forall fun t ht y hy => part_deriv (hy.1 t (uIoc_subset_uIcc ht))

theorem finite (n : ℕ) (hf : ∀ t ∈ uIcc l h, ContDiffAt ℝ ∞ f (x,t)) :
    ContDiffAt ℝ n (fun y => ∫ t in l..h, f (y,t)) x := by
  have hn := tube (f := f) (x := x) (l := l) (h := h)
    (fun t ht => (hf t ht).of_le (by simp))
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffAt_zero]
    exact ⟨_,hn,fun y hy => (fixed_deriv hy).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun y => ∫ t in l..h, part f (y,t),⟨_,hn,fun _ hy => fixed_deriv hy⟩,?_⟩
    have hd : ∀ t ∈ uIcc l h, ContDiffAt ℝ ∞ (part f) (x,t) :=
      fun t ht => part_smooth (hf t ht)
    exact ih hd (tube (fun t ht => (hd t ht).of_le (by simp)))

theorem fixed (hf : ∀ t ∈ uIcc l h, ContDiffAt ℝ ∞ f (x,t)) :
    ContDiffAt ℝ ∞ (fun y => ∫ t in l..h, f (y,t)) x :=
  contDiffAt_infty.mpr fun n => finite n hf

theorem variable_lower {g : ℝ × ℝ → ℝ} {r : ℝ} (hl : l ≤ h)
    (hf : ∀ t ∈ Icc l h, ContDiffAt ℝ ∞ g (r,t)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => ∫ t in p.2..h, g (p.1,t)) (r,l) := by
  let b (P : (ℝ × ℝ) × ℝ) : ℝ × ℝ := (P.1.1, (h - P.1.2)*P.2 + P.1.2)
  have hs (P : (ℝ × ℝ) × ℝ) : ContDiffAt ℝ ∞ b P := by unfold b; fun_prop
  have he : ∀ t ∈ uIcc (0:ℝ) 1, ContDiffAt ℝ ∞ (g ∘ b) ((r,l),t) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hb : (h-l)*t + l ∈ Icc l h :=
      ⟨le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hl) ht.1),
       by linarith [mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hl)]⟩
    exact (hf _ hb).comp (f := b) ((r,l),t) (hs _)
  have heq : (fun p : ℝ × ℝ => ∫ t in p.2..h, g (p.1,t)) =
      fun p : ℝ × ℝ => (h-p.2) * ∫ t in (0:ℝ)..1, (g ∘ b) (p,t) := by
    funext p
    have hq := intervalIntegral.smul_integral_comp_mul_add (a := (0:ℝ)) (b := 1)
      (fun t => g (p.1,t)) (h-p.2) p.2
    simpa only [Function.comp_apply,b,smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel] using hq.symm
  rw [heq]
  exact (contDiffAt_const.sub contDiffAt_snd).mul (fixed he)

end Nobili.Column
