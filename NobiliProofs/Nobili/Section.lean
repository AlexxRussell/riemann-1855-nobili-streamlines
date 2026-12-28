module

public import NobiliProofs.Nobili.Meridian
public import NobiliProofs.Nobili.Dilation

@[expose] public section

/-! # Restriction back to a physical half-plane

A fixed radial half-plane is linear in the two meridian variables.
This makes all second derivatives in the curvature formula literal
partial derivatives of the original stream function.
-/

open Filter Topology
open scoped ContDiff
noncomputable section
namespace Nobili

open DilationAux

def poleAxis : X := EuclideanSpace.single 0 1

def embed : M →L[ℝ] E :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight poleAxis).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] theorem embed_apply (p : M) : embed p = (p.1 • poleAxis,p.2) := rfl

@[simp] theorem poleAxis_norm : ‖poleAxis‖ = 1 := by simp [poleAxis]

variable {v q : M → ℝ} {p : M} {F : E → ℝ} {a h c : ℝ}

theorem embed_radius (hp : 0 < p.1) : ‖(embed p).1‖ = p.1 := by
  simp [norm_smul,abs_of_pos hp]

theorem embed_nonzero (hp : 0 < p.1) : (embed p).1 ≠ 0 :=
  norm_pos_iff.mp ((embed_radius hp).symm ▸ hp : 0 < ‖(embed p).1‖)

theorem embed_inside (hl : liquid h c p) : innerCyl h c (embed p) := by
  refine ⟨hl.2.1,hl.2.2.imp_right (fun hx => ?_)⟩
  rw [embed_radius hl.1]
  exact hx

theorem AxisExtension.restrict (e : AxisExtension v q a h) (hp : 0 < p.1) :
    v =ᶠ[𝓝 p] stream (liftQ q) ∘ embed := by
  filter_upwards [continuous_fst.continuousAt.eventually (eventually_gt_nhds hp)] with y hy
  have he := (e.agree (embed_nonzero hy)).self_of_nhds
  rw [Function.comp_apply,project,embed_radius hy] at he
  exact he.symm

theorem restrict_first (hf : ContDiffAt ℝ ∞ F (embed p)) (he : v =ᶠ[𝓝 p] F ∘ embed)
    (U : M) : fderiv ℝ v p U = first F (embed p) (embed U) := by
  rw [he.fderiv_eq]
  have ht := (hf.differentiableAt (by simp)).hasFDerivAt.comp p embed.hasFDerivAt
  exact congrArg (fun L : M →L[ℝ] ℝ => L U) ht.fderiv

theorem restrict_second (hf : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ F (embed y))
    (he : v =ᶠ[𝓝 p] F ∘ embed) (U V : M) :
    fderiv ℝ (fun y => fderiv ℝ v y V) p U = second F (embed p) (embed U) (embed V) := by
  have hg : (fun y => fderiv ℝ v y V) =ᶠ[𝓝 p] dir (embed V) F ∘ embed := by
    filter_upwards [hf,he.eventuallyEq_nhds] with y hy hy'
    exact restrict_first hy hy' V
  exact (restrict_first (smooth_dir hf.self_of_nhds (embed V)) hg U).trans
    (dir_dir hf.self_of_nhds (embed V) (embed U))

end Nobili
