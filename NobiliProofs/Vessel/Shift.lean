module

public import NobiliProofs.Vessel.Average
public import NobiliProofs.Vessel.Dual
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# Moving the angular integration path

For a harmonic pair (G,H), consider the integral of G on
(x cos θ, z + y sin θ) with uniform angular measure. Along a variation
with velocity (b y, b x), the derivative of the integrand is the
angular derivative of -b H. There is no endpoint term.
-/

open Real Filter Topology Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace Nobili.Vessel

variable {G H : M → ℝ} {c T : ℝ}

theorem path_d (h : ContDiff ℝ ∞ G) {x y : ℝ → ℝ} {u a b : ℝ}
    (hx : HasDerivAt x a u) (hy : HasDerivAt y b u) :
    HasDerivAt (fun t => G (x t,y t))
      (a * dr G (x u,y u) + b * dz G (x u,y u)) u := by
  have hv : HasDerivAt (fun t => (x t,y t)) (a,b) u := HasDerivAt.prodMk hx hy
  refine ((h.differentiable (by simp) (x u,y u)).hasFDerivAt.comp_hasDerivAt u hv).congr_deriv ?_
  have he : (a,b) = a • ((1,0) : M) + b • ((0,1) : M) := by simp [Prod.smul_mk,Prod.mk_add_mk]
  rw [he,map_add,map_smul,map_smul]
  rfl

def ringMean (G : M → ℝ) (x y z : ℝ) :=
  ∫ t in (0:ℝ)..2*π, G (x*cos t,z+y*sin t)

theorem ringMean_zero (G : M → ℝ) (x z : ℝ) : ringMean G x 0 z = average G (x,z) := by
  simp [ringMean,average_eq]

theorem ringMean_smooth {X Y : ℝ → ℝ} (hg : ContDiff ℝ ∞ G)
    (hx : ContDiff ℝ ∞ X) (hy : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (fun p : M => ringMean G (X p.1) (Y p.1) p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  apply Column.fixed (f := fun q : M × ℝ => G (X q.1.1 * cos q.2,q.1.2+Y q.1.1*sin q.2))
  intro t _
  fun_prop

theorem Planar.drift (hp : Planar c T G H) {X Y : ℝ → ℝ} {u b : ℝ}
    (hx : ContDiffAt ℝ ∞ X u) (hy : ContDiffAt ℝ ∞ Y u)
    (dx : HasDerivAt X (b * Y u) u) (dy : HasDerivAt Y (b * X u) u)
    (hx₀ : 0 ≤ X u) (hxc : X u ≤ c) (z : ℝ) :
    HasDerivAt (fun s => ringMean G (X s) (Y s) z) 0 u := by
  let p (t : ℝ) : M := (X u*cos t,z + Y u*sin t)
  let d (t : ℝ) := b * Y u * cos t * dr G (p t) + b * X u * sin t * dz G (p t)
  have hd (t : ℝ) : HasDerivAt (fun w => -b * H (p w)) (d t) t := by
    have hw : (p t).1 ≤ c := by
      exact le_trans (show X u*cos t ≤ X u by
        simpa using mul_le_mul_of_nonneg_left (cos_le_one t) hx₀) hxc
    have ht := path_d hp.second ((hasDerivAt_cos t).const_mul (X u))
      (((hasDerivAt_sin t).const_mul (Y u)).const_add z)
    refine (ht.const_mul (-b)).congr_deriv ?_
    change -b*(X u * -sin t * dr H (p t) + Y u * cos t * dz H (p t)) = d t
    rw [hp.hx _ hw,hp.hz _ hw]
    unfold d
    ring
  have hi : Continuous d := by
    have h₁ := (radial_smooth hp.first).continuous
    have h₂ := (vertical_smooth hp.first).continuous
    unfold d p
    fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 2*π)
    (f' := d) (fun t _ => hd t) (hi.intervalIntegrable _ _)
  have hper : p (2*π) = p 0 := by simp [p]
  rw [hper,sub_self] at he
  refine (fixed_line (x := u) (d := d)
    (F := fun q => G (X q.1 * cos q.2,z + Y q.1 * sin q.2)) ?_ ?_).congr_deriv he
  · intro t
    have hg := hp.first
    have hX := hx.comp (f := Prod.fst) (u,t) contDiffAt_fst
    have hY := hy.comp (f := Prod.fst) (u,t) contDiffAt_fst
    apply ContDiffAt.of_le (n := ∞) _ (by simp)
    exact hg.contDiffAt.comp (u,t)
      ((hX.mul contDiffAt_snd.cos).prodMk (contDiffAt_const.add (hY.mul contDiffAt_snd.sin)))
  · intro t
    exact path_d hp.first (dx.mul_const (cos t)) ((dy.mul_const (sin t)).const_add z)

end Nobili.Vessel
