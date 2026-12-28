module

public import NobiliProofs.Field
public import NobiliProofs.Lines.Unique

@[expose] public section

/-!
# Uniqueness of the Green data

The previously proved stream uniqueness identifies the vertical
derivatives of the two potentials. Integration from the plate fixes
their additive constant. Take a one-sided limit for values on the wall.
-/

open Filter Topology Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace Nobili

namespace GreenPotential

variable {a h c r z : ℝ} {u w : M → ℝ}

theorem same_vertical (p : GreenPotential u a h c) (q : GreenPotential w a h c)
    (hr : 0 < r) (hw : c = 0 ∨ r < c) (hz : |z| < h) :
    dz u (r,z) = dz w (r,z) := by
  have he : normalized u h c =ᶠ[𝓝 (r,z)] normalized w h c := by
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hr)] with x hx
    exact Proof.stream_unique a h c _ _ _ _ p.construct q.construct x.1 x.2 hx
  have hi : liquid h c (r,z) := ⟨hr,hz,hw⟩
  apply mul_left_cancel₀ hr.ne'
  have hx : dr (normalized u h c) (r,z) = dr (normalized w h c) (r,z) := by
    rw [dr,dr,he.fderiv_eq]
  exact ((p.construct.radial_eq _ hi).symm.trans hx).trans (q.construct.radial_eq _ hi)

theorem zero_plate (p : GreenPotential u a h c) (hr : 0 < r) (hw : c = 0 ∨ r < c) :
    u (r,0) = 0 := by
  have he := p.grounded r 0 hr hw (by simpa using (p.height.trans_le p.top).le)
  rw [neg_zero] at he
  linarith

theorem same_up (p : GreenPotential u a h c) (q : GreenPotential w a h c)
    (hr : 0 < r) (hw : c = 0 ∨ r < c) (hz : 0 ≤ z) (ht : z ≤ h) :
    u (r,z) = w (r,z) := by
  let f := fun t => u (r,t) - w (r,t)
  have hd (t : ℝ) (he : t ∈ Icc 0 z) :
      HasDerivAt f (dz u (r,t) - dz w (r,t)) t := by
    have hh : |t| ≤ h := by rw [abs_of_nonneg he.1]; exact he.2.trans ht
    exact (along_z (p.regular r t hr (weak_side hw) hh)).sub
      (along_z (q.regular r t hr (weak_side hw) hh))
  have hf : ContinuousOn f (Icc 0 z) :=
    fun t he => (hd t he).continuousAt.continuousWithinAt
  have he (t : ℝ) (hi : t ∈ Ioo 0 z) : HasDerivAt f 0 t := by
    have hh : |t| < h := by rw [abs_of_pos hi.1]; exact hi.2.trans_le ht
    exact (hd t (Ioo_subset_Icc_self hi)).congr_deriv
      (sub_eq_zero.mpr (p.same_vertical q hr hw hh))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz hf
    (f' := fun _ => 0) he intervalIntegrable_const
  apply sub_eq_zero.mp
  simpa [f,p.zero_plate hr hw,q.zero_plate hr hw] using hi.symm

theorem same_inside (p : GreenPotential u a h c) (q : GreenPotential w a h c)
    (hr : 0 < r) (hw : c = 0 ∨ r < c) (hz : |z| ≤ h) :
    u (r,z) = w (r,z) := by
  rcases le_total 0 z with h₀|h₀
  · exact p.same_up q hr hw h₀ ((le_abs_self _).trans hz)
  · have he := p.same_up q hr hw (neg_nonneg.mpr h₀) ((neg_le_abs _).trans hz)
    rw [p.grounded _ _ hr hw hz,q.grounded _ _ hr hw hz] at he
    exact neg_injective he

end GreenPotential

theorem Proof.potential_unique : ∀ (a h c : ℝ) (u w : ℝ × ℝ → ℝ),
  Nobili.GreenPotential u a h c → Nobili.GreenPotential w a h c →
  ∀ r z : ℝ, 0 < r → (c = 0 ∨ r ≤ c) → |z| ≤ h → u (r,z) = w (r,z) := by
  intro a h c u w p q r z hr hw hz
  have h₁ := (GreenPotential.along_r (p.regular r z hr hw hz)).continuousAt
  have h₂ := (GreenPotential.along_r (q.regular r z hr hw hz)).continuousAt
  apply tendsto_nhds_unique_of_eventuallyEq
    (h₁.continuousWithinAt (s := Iio r)) (h₂.continuousWithinAt (s := Iio r))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr)] with x hx hx₀
  exact p.same_inside q hx₀ (hw.imp_right (lt_of_lt_of_le hx)) hz

end Nobili
