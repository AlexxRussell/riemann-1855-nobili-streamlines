module

public import NobiliProofs.Field.Source
public import Mathlib.Analysis.Calculus.Deriv.Abs

@[expose] public section

/-!
# The regular part of the axis

For small radius above the source the divided stream equals a genuine
integral of a smooth function of squared radius and height. Truncating
its lower endpoint at the roof gives a continuous zero extension.
-/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili.GreenPotential

variable {u W : M → ℝ} {a h c r z δ : ℝ}

def primitive (W : M → ℝ) (a h : ℝ) (p : M) : ℝ :=
  (∫ t in p.2..h, density W a h (p.1,t)) / 2

def extension (u W : M → ℝ) (δ a h c : ℝ) (p : M) : ℝ :=
  if p.1 < δ^2 ∧ a < |p.2| then
    primitive W a h (p.1,min |p.2| h)
  else
    (2 - normalized u h c (Real.sqrt p.1,p.2)) / (2*p.1)

theorem Remainder.identity (e : Remainder u W δ a h c) (p : GreenPotential u a h c)
    (hr : 0 < r) (hδ : r < δ) (hz : 0 ≤ z) (ht : z ≤ h) :
    raw u h (r,z) = 2 - 2*r^2*primitive W a h (r^2,z) := by
  have hi : (∫ t in z..h, r * dr u (r,t)) =
      ∫ t in z..h, -(r^2)*density W a h (r^2,t) := by
    apply intervalIntegral.integral_congr
    intro t hh
    rw [uIcc_of_le ht] at hh
    change r * dr u (r,t) = -(r^2)*density W a h (r^2,t)
    rw [e.flux p hr hδ (hz.trans hh.1) hh.2]
    ring
  unfold raw primitive
  dsimp only
  rw [hi,intervalIntegral.integral_const_mul]
  ring

theorem Remainder.value (e : Remainder u W δ a h c) (p : GreenPotential u a h c)
    (hr : 0 < r) (z : ℝ) :
    normalized u h c (r,z) = 2 - 2*r^2 * extension u W δ a h c (r^2,z) := by
  simp only [extension]
  split
  · next he =>
    have hδ : r < δ := by nlinarith [e.radius]
    have hev : normalized u h c (r,z) = normalized u h c (r,|z|) := by
      rcases le_total 0 z with hz|hz
      · rw [abs_of_nonneg hz]
      · rw [abs_of_nonpos hz,p.reflected hr]
    rw [hev]
    rcases le_total |z| h with ht|ht
    · rw [p.extend_closed hr (weak_side (e.narrow hδ)) (by rwa [abs_abs]),min_eq_left ht]
      exact e.identity p hr hδ (abs_nonneg _) ht
    · rw [min_eq_right ht,normalized,ite_eq_right (by
        simp only [abs_abs]
        exact fun h' => h'.1.not_ge ht)]
      simp [primitive]
  · rw [Real.sqrt_sq hr.le]
    field_simp
    ring

theorem Remainder.prim (e : Remainder u W δ a h c) (ha : 0 < a)
    (hz : a < z) (ht : z ≤ h) : ContDiffAt ℝ ∞ (primitive W a h) (0,z) :=
  (Column.variable_lower (g := density W a h) ht
    (fun _ hh => e.smooth_density ha (hz.trans_le hh.1) hh.2)).div_const 2

theorem Remainder.agree (e : Remainder u W δ a h c) (hz : a < |z|) :
    extension u W δ a h c =ᶠ[𝓝 ((0,z) : M)]
      fun Q => primitive W a h (Q.1,min |Q.2| h) := by
  have h₁ : ∀ᶠ Q : M in 𝓝 (0,z), Q.1 < δ^2 :=
    continuous_fst.continuousAt.eventually (gt_mem_nhds (pow_pos e.radius 2))
  have h₂ : ∀ᶠ Q : M in 𝓝 (0,z), a < |Q.2| :=
    continuous_snd.abs.continuousAt.eventually (lt_mem_nhds hz)
  filter_upwards [h₁,h₂] with Q hq ht using ite_eq_left ⟨hq,ht⟩

theorem Remainder.axis (e : Remainder u W δ a h c) (p : GreenPotential u a h c) :
    AxisExtension (normalized u h c) (extension u W δ a h c) a h := by
  refine ⟨fun r z hr => e.value p hr z,?_,?_,?_,?_⟩
  · intro z
    simp [extension]
  · intro z hz
    by_cases hi : h < |z|
    · have h₂ : ∀ᶠ Q : M in 𝓝 (0,z), h < |Q.2| :=
        continuous_snd.abs.continuousAt.eventually (lt_mem_nhds hi)
      refine (continuousAt_const (y := (0:ℝ))).congr ?_
      filter_upwards [e.agree hz,h₂] with Q hq ht
      rw [hq,min_eq_right ht.le]
      simp [primitive]
    have hv : a < min |z| h := by rw [min_eq_left (le_of_not_gt hi)]; exact hz
    have hc := e.prim p.height hv (min_le_right ..)
    have hd : ContinuousAt (fun Q : M => (Q.1,min |Q.2| h)) (0,z) :=
      continuousAt_fst.prodMk (continuousAt_snd.abs.min continuousAt_const)
    have hf : ContinuousAt (fun Q : M => primitive W a h (Q.1,min |Q.2| h)) (0,z) := by
      exact ContinuousAt.comp (f := fun Q : M => (Q.1,min |Q.2| h)) (g := primitive W a h)
        (x := ((0:ℝ),z)) hc.continuousAt hd
    exact hf.congr (e.agree hz).symm
  · intro z hz ht
    have hn : z ≠ 0 := abs_pos.mp (p.height.trans hz)
    have hv : ContDiffAt ℝ ∞ (fun Q : M => (Q.1,|Q.2|)) (0,z) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.abs hn)
    refine ((e.prim p.height hz ht.le).comp (0,z) hv).congr_of_eventuallyEq ?_
    have h₂ : ∀ᶠ Q : M in 𝓝 (0,z), |Q.2| < h :=
      continuous_snd.abs.continuousAt.eventually (gt_mem_nhds ht)
    filter_upwards [e.agree hz,h₂] with Q hq ht'
    rw [hq,min_eq_left ht'.le]
    rfl
  · intro z hz ht
    rw [(e.agree hz).self_of_nhds]
    simp [min_eq_right ht,primitive]

end Nobili.GreenPotential
