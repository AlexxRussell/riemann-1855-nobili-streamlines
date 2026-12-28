module

public import NobiliProofs.Lines.Continuity
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# Smooth graphs and the strict second derivative

Invert (r,z) ↦ (r,v(r,z)) locally. Continuity puts the chosen graph
inside the neighborhood on which the inverse identity is exact.
-/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili

variable {u v : M → ℝ} {a h c r s R : ℝ} {g : ℝ → ℝ}

private theorem chart_inj (p : M) (hv : 0 < dz v p) :
    Function.Injective ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ v p)) := by
  intro x y h
  have h₁ := congrArg Prod.fst h
  change x.1 = y.1 at h₁
  have h₂ : fderiv ℝ v p x = fderiv ℝ v p y := congrArg Prod.snd h
  have he : x-y = (x.2 - y.2) • ((0,1) : M) := by ext <;> simp [h₁]
  have hz : (x.2-y.2) * dz v p = 0 := by
    change (x.2-y.2) • fderiv ℝ v p (0,1) = 0
    rw [← map_smul,← he,map_sub,h₂,sub_self]
  exact Prod.ext h₁ (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hv.ne'))

theorem chart_smooth (hv : ContDiffAt ℝ ∞ v (r,g r)) (hz : 0 < dz v (r,g r))
    (hg : ContinuousAt g r) (he : ∀ᶠ t in 𝓝 r, v (t,g t) = s) :
    ContDiffAt ℝ ∞ g r := by
  let f (x : M) : M := (x.1,v x)
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ v (r,g r))
  let A : M ≃L[ℝ] M := (LinearEquiv.ofInjectiveEndo L.toLinearMap
    (chart_inj _ hz)).toContinuousLinearEquiv
  have hf : ContDiffAt ℝ ∞ f (r,g r) := contDiffAt_fst.prodMk hv
  have hd : HasFDerivAt f (A : M →L[ℝ] M) (r,g r) :=
    hasFDerivAt_fst.prodMk (hv.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let inv := hf.localInverse hd hn
  have hi : ContDiffAt ℝ ∞ inv (r,s) := by
    have hi' := hf.to_localInverse hd hn
    rwa [show f (r,g r) = (r,s) from Prod.ext rfl he.self_of_nhds] at hi'
  have hl : ∀ᶠ x in 𝓝 (r,g r), inv (f x) = x :=
    (hf.hasStrictFDerivAt hd hn).eventually_left_inverse
  have ha : ContDiffAt ℝ ∞ (fun t => (t,s)) r := contDiffAt_id.prodMk contDiffAt_const
  have hb : ContDiffAt ℝ ∞ (fun t => (inv (t,s)).2) r := (hi.comp r ha).snd
  apply hb.congr_of_eventuallyEq
  have hx : Tendsto (fun t => (t,g t)) (𝓝 r) (𝓝 (r,g r)) := continuousAt_id.prodMk hg
  filter_upwards [he,hx.eventually hl] with t ht ht'
  rw [show f (t,g t) = (t,s) from Prod.ext rfl ht] at ht'
  exact (congrArg Prod.snd ht').symm

theorem Level.graph (l : Level v a h c s R g) (p : StokesStream u v a h c)
    (hs : 0 < s) (ht : s < 2) (hr : r ∈ Ioo 0 R) : ContDiffAt ℝ ∞ g r := by
  have hi := column (l.interior _ hr) hr.1 (inside_left hr.2.le l.side)
  have hc := (l.cont p hs ht).continuousAt (Icc_mem_nhds hr.1 hr.2)
  refine chart_smooth (p.smooth _ hi) (p.signs _ hi (l.interior _ hr).1).1 hc (s := s) ?_
  filter_upwards [isOpen_Ioo.eventually_mem hr] with t ht' using l.value _ ⟨ht'.1,ht'.2.le⟩

theorem Level.bend (l : Level v a h c s R g) (p : StokesStream u v a h c)
    (hs : 0 < s) (ht : s < 2) (hr : r ∈ Ioo 0 R) :
    deriv (deriv g) r < 0 := by
  have hi := column (l.interior _ hr) hr.1 (inside_left hr.2.le l.side)
  have hd : ContDiffAt ℝ ∞ (deriv g) r :=
    (l.graph p hs ht hr).derivWithin (by simp)
  refine no_inflections p (g := g) (g' := deriv g) (s := s) hi (l.interior _ hr).1 ?_ ?_
    (hd.differentiableAt (by simp)).hasDerivAt
  · filter_upwards [isOpen_Ioo.eventually_mem hr] with t ht' using l.value _ ⟨ht'.1,ht'.2.le⟩
  · filter_upwards [isOpen_Ioo.eventually_mem hr] with t ht' using
      ((l.graph p hs ht ht').differentiableAt (by simp)).hasDerivAt

end Nobili
