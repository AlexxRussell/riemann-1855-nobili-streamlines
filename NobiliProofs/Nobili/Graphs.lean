module

public import NobiliProofs.Nobili.Meridian
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Second derivative of a streamline

Differentiate the identity v(t,g(t)) = s twice. This is a local statement
about an arbitrary graph, including any twice differentiable segment of
a current line. No orientation or a priori concavity is assumed.
-/

open Filter Topology
open scoped ContDiff
noncomputable section
namespace Nobili

theorem liquid_open (h c : ℝ) : IsOpen {p : M | liquid h c p} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have h₁ := continuous_fst.continuousAt.eventually (eventually_gt_nhds hp.1)
  have h₂ := continuous_snd.continuousAt.abs.eventually (gt_mem_nhds hp.2.1)
  rcases hp.2.2 with he | he
  · filter_upwards [h₁,h₂] with y hy hz
    exact ⟨hy,hz,Or.inl he⟩
  · filter_upwards [h₁,h₂,continuous_fst.continuousAt.eventually (gt_mem_nhds he)] with y hy hz hc
    exact ⟨hy,hz,Or.inr hc⟩

private theorem dir_graph (v : M → ℝ) (x : M) (m : ℝ) :
    fderiv ℝ v x (1,m) = dr v x + m * dz v x := by
  have he : ((1,m) : M) = (1,0) + m • ((0,1) : M) := by ext <;> simp
  rw [he,map_add,map_smul]
  rfl

private theorem dir_second (v : M → ℝ) (x : M) (hs : ContDiffAt ℝ ∞ v x) (U V : M) :
    fderiv ℝ (fun y => fderiv ℝ v y V) x U = fderiv ℝ (fderiv ℝ v) x U V := by
  have hh : ContDiffAt ℝ ∞ (fderiv ℝ v) x := hs.fderiv_right (by simp)
  have hd := (ContinuousLinearMap.apply ℝ ℝ V).hasFDerivAt.comp x
    ((hh.differentiableAt (by simp)).hasFDerivAt)
  exact congrArg (fun L : M →L[ℝ] ℝ => L U) hd.fderiv

private theorem mixed (v : M → ℝ) (x : M) (hs : ContDiffAt ℝ ∞ v x) :
    dz (dr v) x = dr (dz v) x := by
  have symm := (contDiffAt_infty.mp hs 2).isSymmSndFDerivAt (by simp)
  exact (dir_second v x hs (0,1) (1,0)).trans ((symm (0,1) (1,0)).trans
    (dir_second v x hs (1,0) (0,1)).symm)

/-- Implicit differentiation with no assumption on the sign of v_z. -/
theorem level_identity {v : M → ℝ} {g g' : ℝ → ℝ} {r b s : ℝ}
    (hv : ∀ᶠ x in 𝓝 (r,g r), ContDiffAt ℝ ∞ v x)
    (hl : ∀ᶠ t in 𝓝 r, v (t,g t) = s)
    (hg : ∀ᶠ t in 𝓝 r, HasDerivAt g (g' t) t) (hb : HasDerivAt g' b r) :
    b * dz v (r,g r) ^ 3 = -numerator v (r,g r) := by
  let X (t : ℝ) := (t,g t)
  have hx : HasDerivAt X (1,g' r) r := (hasDerivAt_id' r).prodMk hg.self_of_nhds
  have he : (fun t => dr v (X t) + g' t * dz v (X t)) =ᶠ[𝓝 r] (fun _ => 0) := by
    have hn : (v ∘ X) =ᶠ[𝓝 r] fun _ => s := hl
    filter_upwards [hg,hx.continuousAt.eventually hv,hn.eventuallyEq_nhds] with t ht ht' ht''
    have dh : HasDerivAt X (1,g' t) t := (hasDerivAt_id' t).prodMk ht
    have hz := (ht'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t dh
    rw [← dir_graph]
    exact hz.unique ((hasDerivAt_const t s).congr_of_eventuallyEq ht'')
  have hs := hv.self_of_nhds
  have diff (W : M) :
      HasDerivAt ((fun y => fderiv ℝ v y W) ∘ X)
        (dr (fun y => fderiv ℝ v y W) (X r) + g' r * dz (fun y => fderiv ℝ v y W) (X r)) r := by
    have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ v) (X r) := hs.fderiv_right (by simp)
    have h₂ := h₁.clm_apply (contDiffAt_const (c := W))
    rw [← dir_graph]
    exact (h₂.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r hx
  have h₂ := ((diff (1,0)).fun_add (hb.fun_mul (diff (0,1)))).unique
    ((hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq he)
  change dr (dr v) (X r) + g' r * dz (dr v) (X r) +
    (b * dz v (X r) + g' r * (dr (dz v) (X r) + g' r * dz (dz v) (X r))) = 0 at h₂
  rw [mixed v _ hs] at h₂
  have h₁ : dr v (X r) = -(g' r * dz v (X r)) := eq_neg_of_add_eq_zero_left he.self_of_nhds
  change b * dz v (X r) ^ 3 = -numerator v (X r)
  rw [numerator,h₁]
  linear_combination (dz v (X r))^2 * h₂

end Nobili
