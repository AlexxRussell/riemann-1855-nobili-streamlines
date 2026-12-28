module

public import NobiliProofs.Vessel.Axis
public import NobiliProofs.Vessel.Laplace

@[expose] public section

/-!
# Projecting the correction onto the boundary symmetries

Reflection in a horizontal line changes the sign of its first vertical
derivative and preserves the equation and the squared-radius extension.
-/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili.Vessel

structure Correction (c : ℝ) (F : M → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  laplace : ∀ r z : ℝ, 0 < r → r ≤ c →
    dr (dr F) (r,z) + dr F (r,z) / r + dz (dz F) (r,z) = 0
  axis : ∃ W : M → ℝ, ContDiff ℝ ∞ W ∧ ∀ r z : ℝ, 0 < r → r < c/2 →
    F (r,z) = W (r^2,z)

def blend (d k : ℝ) (F : M → ℝ) (p : M) := (F p + d * F (p.1,k-p.2))/2

variable {F G H : M → ℝ} {c T : ℝ}

theorem Planar.correction (hp : Planar c T G H) (hc : 0 < c) :
    Correction c (average G) :=
  ⟨average_smooth hp.first,fun _ z hr hw => hp.laplace hr hw z,hp.axis hc⟩

theorem blend_smooth (d k : ℝ) (hf : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (blend d k F) := by
  unfold blend
  fun_prop

theorem blend_x (d k : ℝ) (hf : ContDiff ℝ ∞ F) :
    dr (blend d k F) = blend d k (dr F) := by
  funext ⟨r,z⟩
  apply (GreenPotential.along_r (r := r) (z := z) (blend_smooth d k hf).contDiffAt).unique
  exact ((GreenPotential.along_r (r := r) (z := z) hf.contDiffAt).add
    ((GreenPotential.along_r (r := r) (z := k-z) hf.contDiffAt).const_mul d)).div_const 2

theorem blend_z (d k : ℝ) (hf : ContDiff ℝ ∞ F) :
    dz (blend d k F) = blend (-d) k (dz F) := by
  funext ⟨r,z⟩
  apply (GreenPotential.along_z (r := r) (z := z) (blend_smooth d k hf).contDiffAt).unique
  have hd := (GreenPotential.along_z (r := r) (z := k-z) hf.contDiffAt).comp z
    ((hasDerivAt_id' z).const_sub k)
  refine (((GreenPotential.along_z (r := r) (z := z) hf.contDiffAt).add
    (hd.const_mul d)).div_const 2).congr_deriv ?_
  simp only [blend]
  ring

theorem Correction.project (hf : Correction c F) (d k : ℝ) : Correction c (blend d k F) := by
  refine ⟨blend_smooth _ _ hf.smooth,?_,?_⟩
  · intro r z hr hw
    rw [blend_x _ _ hf.smooth,blend_x _ _ (radial_smooth hf.smooth),
      blend_z _ _ hf.smooth,blend_z _ _ (vertical_smooth hf.smooth),neg_neg]
    simp only [blend]
    have he := congrArg (fun x : ℝ => d * x) (hf.laplace r (k-z) hr hw)
    linear_combination (hf.laplace r z hr hw) / 2 + he / 2
  · obtain ⟨W,hs,he⟩ := hf.axis
    refine ⟨blend d k W,blend_smooth _ _ hs,?_⟩
    intro r z hr hw
    simp only [blend,he r _ hr hw]

end Nobili.Vessel
