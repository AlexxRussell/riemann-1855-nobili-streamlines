module

public import NobiliProofs.Vessel.Shift

@[expose] public section

/-!
# Smoothness in squared radius

Move along a hyperbola from (r,0) to coordinates affine in r².
The latter formula is smooth on both sides of r² = 0.
-/

open Real Filter Topology Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace Nobili.Vessel

def horiz (s t : ℝ) := (s/t+t)/2
def vert (s t : ℝ) := (s/t-t)/2

variable {G H : M → ℝ} {r c T t : ℝ}

theorem horiz_d (s : ℝ) (ht : 0 < t) :
    HasDerivAt (horiz s) ((-1/t)*vert s t) t := by
  have hd := (hasDerivAt_const t s).div (hasDerivAt_id' t) ht.ne'
  refine ((hd.add (hasDerivAt_id' t)).div_const 2).congr_deriv ?_
  unfold vert
  field_simp
  ring

theorem vert_d (s : ℝ) (ht : 0 < t) :
    HasDerivAt (vert s) ((-1/t)*horiz s t) t := by
  have hd := (hasDerivAt_const t s).div (hasDerivAt_id' t) ht.ne'
  refine ((hd.sub (hasDerivAt_id' t)).div_const 2).congr_deriv ?_
  unfold horiz
  field_simp
  ring

theorem Planar.axis (hp : Planar c T G H) (hc : 0 < c) :
    ∃ W : M → ℝ, ContDiff ℝ ∞ W ∧ ∀ r z : ℝ, 0 < r → r < c/2 →
      average G (r,z) = W (r^2,z) := by
  refine ⟨fun p => ringMean G (horiz p.1 (c/2)) (vert p.1 (c/2)) p.2,?_,?_⟩
  · apply ringMean_smooth (X := fun s => horiz s (c/2)) (Y := fun s => vert s (c/2)) hp.first
    · unfold horiz
      fun_prop
    · unfold vert
      fun_prop
  · intro r z hr hw
    let f (t : ℝ) := ringMean G (horiz (r^2) t) (vert (r^2) t) z
    have hd (t : ℝ) (ht : t ∈ uIcc r (c/2)) : HasDerivAt f 0 t := by
      rw [uIcc_of_le hw.le] at ht
      have ht₀ : 0 < t := hr.trans_le ht.1
      refine hp.drift ?_ ?_ (horiz_d (r^2) ht₀) (vert_d (r^2) ht₀) ?_ ?_ z
      · unfold horiz
        fun_prop (disch := positivity)
      · unfold vert
        fun_prop (disch := positivity)
      · unfold horiz
        positivity
      · have hh : r^2/t ≤ t := (div_le_iff₀ ht₀).mpr (by nlinarith [ht.1])
        unfold horiz
        exact (show (r^2/t+t)/2 ≤ t by linarith only [hh]).trans
          (ht.2.trans (half_le_self hc.le))
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := r) (b := c/2)
      (f' := fun _ => (0:ℝ)) hd intervalIntegrable_const
    have hx : horiz (r^2) r = r := by unfold horiz; field_simp; ring
    have hy : vert (r^2) r = 0 := by unfold vert; field_simp; ring
    have heq : f r = average G (r,z) := by unfold f; rw [hx,hy,ringMean_zero]
    rw [← heq]
    change f r = f (c/2)
    exact (sub_eq_zero.mp (by simpa using he.symm : f (c/2) - f r = 0)).symm

end Nobili.Vessel
