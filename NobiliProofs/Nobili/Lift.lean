module

public import NobiliProofs.Nobili.Meridian

@[expose] public section

/-! # Passing the two physical stream equations to Cartesian coordinates -/

open Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Nobili

variable {u v q : M → ℝ} {a h c : ℝ} {P : E}

private theorem path_first (D : E) :
    HasDerivAt (path P D) D 0 := by
  simpa only [path,one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const D).const_add P

theorem project_first (hp : P.1 ≠ 0) (D : E) :
    HasDerivAt (project ∘ path P D) (⟪P.1,D.1⟫ / ‖P.1‖,D.2) 0 := by
  have dx : HasDerivAt (fun t : ℝ => P.1 + t • D.1) D.1 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const D.1).const_add P.1
  have dz' : HasDerivAt (fun t : ℝ => P.2 + t • D.2) D.2 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const D.2).const_add P.2
  have hs := dx.norm_sq.sqrt (by simpa using (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)))
  have hr : HasDerivAt (fun t : ℝ => ‖P.1 + t • D.1‖) (⟪P.1,D.1⟫ / ‖P.1‖) 0 := by
    simpa [Real.sqrt_sq (norm_nonneg _),mul_div_mul_left _ _ (two_ne_zero : (2:ℝ) ≠ 0)] using hs
  exact hr.prodMk dz'

theorem projected_deriv (hp : P.1 ≠ 0) (hu : ContDiffAt ℝ ∞ u (project P)) (D : E) :
    first (u ∘ project) P D = fderiv ℝ u (project P) (⟪P.1,D.1⟫ / ‖P.1‖,D.2) := by
  have hv := (hu.comp P (project_smooth hp)).differentiableAt (by simp)
  have hx := hv.hasFDerivAt.comp_hasDerivAt_of_eq 0 (path_first (P := P) D) (by simp [path])
  have he := (hu.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (project_first hp D) (by simp [path])
  exact hx.unique he

theorem StokesStream.current (p : StokesStream u v a h c) (e : AxisExtension v q a h) :
    Current (u ∘ project) (liftQ q) a h c where
  height := p.height
  top := p.top
  wall := p.wall
  smooth := fun _ => p.regular e
  potential := fun P hi hp =>
    (p.potential _ (liquid_project hp hi)).comp P (project_smooth hp)
  cont := fun _ => p.cont_lift e
  outer := fun _ => p.outer_lift e
  reflect := p.even_lift e
  transverse := by
    intro P hi hp j
    have h := liquid_project hp hi
    have hv := projected_deriv hp (p.smooth _ h) (unit (some j))
    have he : (P.1 j / ‖P.1‖, (0:ℝ)) = (P.1 j / ‖P.1‖) • ((1,0) : M) := by simp
    have hn := norm_ne_zero_iff.mpr hp
    rw [first,(e.agree hp).fderiv_eq,← first,hv,projected_deriv hp (p.potential _ h)]
    simp [unit,EuclideanSpace.inner_single_right]
    rw [he,map_smul]
    change (P.1 j / ‖P.1‖) * dr v (project P) = P.1 j * dz u (project P)
    rw [p.radial_eq _ h]
    change (P.1 j / ‖P.1‖) * (‖P.1‖ * _) = _
    field_simp
  vertical := by
    intro P hi hp
    have h := liquid_project hp hi
    have hv := projected_deriv hp (p.smooth _ h) (unit none)
    have he : (‖P.1‖, (0:ℝ)) = ‖P.1‖ • ((1,0) : M) := by simp
    have hn := norm_ne_zero_iff.mpr hp
    rw [first,(e.agree hp).fderiv_eq,← first,hv,projected_deriv hp (p.potential _ h)]
    simp only [unit,inner_zero_right,zero_div,real_inner_self_eq_norm_sq,sq,mul_div_cancel_right₀ _ hn]
    rw [he,map_smul]
    change dz v (project P) = -(‖P.1‖ * dr u (project P))
    rw [p.vertical_eq _ h,neg_mul]
    rfl
  remainder := by
    obtain ⟨C,hC,hp⟩ := p.source
    refine ⟨C,hC,?_⟩
    intro P hi hn
    rw [(e.agree hn).self_of_nhds]
    exact hp _ _ (liquid_project hn hi)

end Nobili
