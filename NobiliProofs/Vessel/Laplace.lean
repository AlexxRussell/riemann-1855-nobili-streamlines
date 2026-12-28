module

public import NobiliProofs.Vessel.Average
public import NobiliProofs.Vessel.Dual

@[expose] public section

/-!
# From the planar equation to the axisymmetric equation

The angular integral of the derivative of sin(t) Gₓ(r cos t,z)
is zero. This supplies exactly the missing radial term.
-/

open Real Filter Topology Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace Nobili.Vessel

variable {G H : M → ℝ} {r c T : ℝ}

theorem integrate_radial (hg : ContDiff ℝ ∞ G) (r z : ℝ) :
    dr (average G) (r,z) = r * ∫ t in (0:ℝ)..2*π, sin t ^ 2 * dr (dr G) (r*cos t,z) := by
  let f (t : ℝ) := cos t * dr G (r*cos t,z)
  let g (t : ℝ) := sin t ^ 2 * dr (dr G) (r*cos t,z)
  have h₁ := (radial_smooth hg).continuous
  have h₂ := (radial_smooth (radial_smooth hg)).continuous
  have hf : Continuous f := by unfold f; fun_prop
  have hi : Continuous g := by unfold g; fun_prop
  have hd (t : ℝ) : HasDerivAt (fun x => sin x * dr G (r*cos x,z))
      (f t - r*g t) t := by
    have hx := (GreenPotential.along_r (r := r*cos t) (z := z)
      (radial_smooth hg).contDiffAt).comp t ((hasDerivAt_cos t).const_mul r)
    refine ((hasDerivAt_sin t).mul hx).congr_deriv ?_
    simp only [f,g,Function.comp_apply]
    ring
  have hm : Continuous (fun t => r*g t) := continuous_const.mul hi
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 2*π)
    (f' := fun t => f t - r*g t) (fun t _ => hd t)
    ((hf.sub hm).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (hm.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,sin_two_pi,sin_zero,zero_mul,zero_mul,sub_zero] at he
  rw [average_x hg]
  exact sub_eq_zero.mp he

theorem Planar.laplace (hp : Planar c T G H) (hr : 0 < r) (hw : r ≤ c) (z : ℝ) :
    dr (dr (average G)) (r,z) + dr (average G) (r,z) / r + dz (dz (average G)) (r,z) = 0 := by
  have hx := (radial_smooth (radial_smooth hp.first)).continuous
  have hz := (vertical_smooth (vertical_smooth hp.first)).continuous
  have hf : Continuous (fun t => cos t ^ 2 * dr (dr G) (r*cos t,z)) := by fun_prop
  have hi : Continuous (fun t => sin t ^ 2 * dr (dr G) (r*cos t,z)) := by fun_prop
  have hj : Continuous (fun t => dz (dz G) (r*cos t,z)) := by fun_prop
  have hs : Continuous (fun t => cos t ^ 2 * dr (dr G) (r*cos t,z) +
      sin t ^ 2 * dr (dr G) (r*cos t,z)) := hf.add hi
  rw [average_xx hp.first,integrate_radial hp.first,average_zz hp.first,
    mul_div_cancel_left₀ _ hr.ne',← intervalIntegral.integral_add (hf.intervalIntegrable _ _)
      (hi.intervalIntegrable _ _),← intervalIntegral.integral_add
        (hs.intervalIntegrable _ _) (hj.intervalIntegrable _ _)]
  have he (t : ℝ) : cos t ^ 2 * dr (dr G) (r*cos t,z) + sin t ^ 2 * dr (dr G) (r*cos t,z)
      + dz (dz G) (r*cos t,z) = 0 := by
    have hm : r*cos t ≤ r := by simpa using mul_le_mul_of_nonneg_left (cos_le_one t) hr.le
    rw [← add_mul,cos_sq_add_sin_sq,one_mul]
    exact hp.harmonic (r*cos t,z) (hm.trans hw)
  simp_rw [he]
  simp

theorem Planar.average_periodic (hp : Planar c T G H) (r z : ℝ) :
    average G (r,z+T) = average G (r,z) := by
  simp_rw [average_eq,hp.periodic]

end Nobili.Vessel
