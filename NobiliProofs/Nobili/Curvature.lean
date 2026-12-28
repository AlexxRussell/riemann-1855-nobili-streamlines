module

public import NobiliProofs.Nobili.Vertical
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# The signed curvature in the meridian plane

Here r and z are unit directions in the chosen half-plane. A radial line
through a nonzero transverse point stays in the same half-plane locally.
No symmetry assumption in the transverse variables is needed.
-/

open Filter Topology
open scoped ContDiff
noncomputable section
namespace Nobili

variable {H : E → ℝ} {a h c : ℝ} {P : E}

def radial (P : E) : E := (‖P.1‖⁻¹ • P.1,0)

def vr (H : E → ℝ) (P : E) := first (stream H) P (radial P)
def vz (H : E → ℝ) (P : E) := first (stream H) P (unit none)
def vrr (H : E → ℝ) (P : E) := second (stream H) P (radial P) (radial P)
def vrz (H : E → ℝ) (P : E) := second (stream H) P (radial P) (unit none)
def vzz (H : E → ℝ) (P : E) := second (stream H) P (unit none) (unit none)

def K (H : E → ℝ) (P : E) : ℝ :=
  vrr H P * vz H P ^ 2 - 2 * vrz H P * vr H P * vz H P + vzz H P * vr H P ^ 2

def curvature (H : E → ℝ) (P : E) : ℝ :=
  K H P / (Real.sqrt (vr H P ^ 2 + vz H P ^ 2)) ^ 3

theorem stream_smooth (hs : ContDiffAt ℝ ∞ H P) : ContDiffAt ℝ ∞ (stream H) P := by
  have hr : ContDiffAt ℝ ∞ (fun Q : E => ‖Q.1‖ ^ 2) P := contDiffAt_fst.norm_sq ℝ
  exact contDiffAt_const.sub ((contDiffAt_const.mul hr).mul hs)

theorem vz_positive (p : Profile H a h c) (hs : SmoothOn H a h c)
    (he : Reflected H) (hr : reg a h c P) (hp : P.1 ≠ 0) (hz : 0 < P.2) :
    0 < vz H P := by
  have ha := vertical_deriv (x := P.1) (z := P.2) (stream_smooth (hs _ hr))
  have hb := vertical_deriv (x := P.1) (z := P.2) (hs _ hr)
  have hv : vz H P = 2 * ‖P.1‖^2 * dropZ H P := by
    apply ha.unique
    refine (((hb.const_mul (2 * ‖P.1‖^2)).const_sub 2)).congr_deriv ?_
    simp [dropZ]
  have hu := dropZ_positive p hs he hr hp hz
  have hx := norm_pos_iff.mpr hp
  rw [hv]
  positivity

private theorem ray_combination (hp : P.1 ≠ 0) (w : ℝ) :
    ray (w-P.2) P = ‖P.1‖ • radial P + w • unit none := by
  have hm := norm_ne_zero_iff.mpr hp
  apply Prod.ext
  · simp [ray,radial,unit,smul_smul,hm]
  · simp [ray,radial,unit]

private theorem meridian_second {f : E → ℝ} {U V : E} (hs : ContDiffAt ℝ ∞ f P)
    (r z : ℝ) :
    second f P (r • U + z • V) (r • U + z • V) =
    r^2 * second f P U U + 2*r*z * second f P U V + z^2 * second f P V V := by
  have he := (hs.isSymmSndFDerivAt
    (by simp)).eq V U
  simp only [second,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,he]
  ring

theorem K_positive (p : Profile H a h c) (hs : SmoothOn H a h c)
    (he : Reflected H) (hr : reg a h c P) (hp : P.1 ≠ 0) (hz : 0 < P.2) :
    0 < K H P := by
  have hd := stream_smooth (hs _ hr)
  have hv := vz_positive p hs he hr hp hz
  let r := ‖P.1‖
  let w := -(r * vr H P) / vz H P
  let d := w - P.2
  have ht : ray d P = r • radial P + w • unit none := ray_combination hp w
  have h₁ : first (stream H) P (ray d P) = 0 := by
    rw [ht]
    simp only [first,map_add,map_smul,smul_eq_mul]
    change r * vr H P + w * vz H P = 0
    rw [show w * vz H P = -(r * vr H P) from div_mul_cancel₀ _ hv.ne',add_neg_cancel]
  have h₂ : second (stream H) P (ray d P) (ray d P) = (r/vz H P)^2 * K H P := by
    rw [ht,meridian_second hd]
    change r^2 * vrr H P + 2*r*w * vrz H P + w^2 * vzz H P = (r/vz H P)^2 * K H P
    unfold w K
    field_simp
    ring
  have hj := path_jet hd (ray d P)
  rw [h₁,h₂] at hj
  have hq := strict_curvature H a h c p hs P hr hp d _ hj
  exact pos_of_mul_pos_right hq (sq_nonneg _)

theorem curvature_positive (p : Profile H a h c) (hs : SmoothOn H a h c)
    (he : Reflected H) (hr : reg a h c P) (hp : P.1 ≠ 0) (hz : 0 < P.2) :
    0 < curvature H P := by
  have hv := vz_positive p hs he hr hp hz
  exact div_pos (K_positive p hs he hr hp hz)
    (pow_pos (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv))) _)

end Nobili
