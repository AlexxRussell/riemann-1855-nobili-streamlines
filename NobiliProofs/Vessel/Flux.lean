module

public import NobiliProofs.Vessel.Symmetry
public import NobiliProofs.Slab.Solution

@[expose] public section

/-!
# Cancelling the wall flux of the image potential
-/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili.Vessel

def defect (a h c z : ℝ) := -dr (Images.solution a h) (c,z)

theorem wall_defect (a : ℝ) {c h : ℝ} (hc : 0 < c) (hh : 0 < h) :
    WallData h (defect a h c) := by
  have he (z : ℝ) := Images.solution_smooth a hh (p := (c,z)) hc
  have hd (z : ℝ) := Images.radial (he z)
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro z
    exact ((GreenPotential.radial (he z)).comp (f := fun t => (c,t)) z
      (contDiffAt_const.prodMk contDiffAt_id)).neg
  · intro z
    have hn : HasDerivAt (fun r => Images.solution a h (r,-z))
        (-dr (Images.solution a h) (c,z)) c :=
      (hd z).neg.congr_of_eventuallyEq (Eventually.of_forall fun r => Images.solution_odd a h r z)
    rw [defect,defect,(hd (-z)).unique hn]
  · intro z
    have hs : HasDerivAt (fun r => Images.solution a h (r,2*h-z))
        (dr (Images.solution a h) (c,z)) c :=
      (hd z).congr_of_eventuallyEq (Eventually.of_forall fun r => Images.solution_even a h r z)
    rw [defect,defect,(hd (2*h-z)).unique hs]

variable {u V : M → ℝ} {p : M}

theorem add_first (e : M) (hu : ContDiffAt ℝ ∞ u p) (hv : ContDiffAt ℝ ∞ V p) :
    fderiv ℝ (u+V) p e = fderiv ℝ u p e + fderiv ℝ V p e := by
  have hd := (hu.differentiableAt (by simp)).hasFDerivAt.add
    (hv.differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun hd.fderiv e

theorem add_second (e : M) (hp : 0 < p.1)
    (hu : ∀ q : M, 0 < q.1 → ContDiffAt ℝ ∞ u q) (hv : ContDiff ℝ ∞ V) :
    fderiv ℝ (fun y => fderiv ℝ (u+V) y e) p e =
      fderiv ℝ (fun y => fderiv ℝ u y e) p e +
      fderiv ℝ (fun y => fderiv ℝ V y e) p e := by
  have he : (fun y => fderiv ℝ (u+V) y e) =ᶠ[𝓝 p]
      (fun y => fderiv ℝ u y e) + (fun y => fderiv ℝ V y e) := by
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hp)] with y hy
    exact add_first e (hu y hy) hv.contDiffAt
  rw [he.fderiv_eq]
  exact add_first e (((hu p hp).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
    ((hv.contDiffAt.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)

theorem Correction.add_laplace {a c h r : ℝ} (hv : Correction c V) (hh : 0 < h)
    (hr : 0 < r) (hw : r ≤ c) (z : ℝ) :
    Images.lap (Images.solution a h + V) (r,z) = 0 := by
  have hs (q : M) (hq : 0 < q.1) := Images.solution_smooth a hh hq
  have h₁ := Images.solution_lap a hh hr z
  have h₂ := hv.laplace r z hr hw
  unfold Images.lap dr dz at h₁ ⊢
  unfold dr dz at h₂
  rw [add_second (p := (r,z)) (1,0) hr hs hv.smooth,
    add_first (1,0) (hs (r,z) hr) hv.smooth.contDiffAt,
    add_second (p := (r,z)) (0,1) hr hs hv.smooth,add_div]
  change _ + _ + (_ / r + _ / r) + (_ + _) = 0
  linarith only [h₁,h₂]

end Nobili.Vessel
