module

public import NobiliProofs.Vessel.Flux

@[expose] public section

/-!
# The Green potential in every finite circular vessel

Add the regular correction to the image solution. Near the source
the regular parts add in squared-radius coordinates. Away from the
axis, compactness supplies the two bounds.
-/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili.Vessel

theorem strip_bound {u : M → ℝ} (hu : ∀ q : M, 0 < q.1 → ContinuousAt u q)
    (c h b : ℝ) (hb : 0 < b) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ r z : ℝ, b ≤ r → r < c → 0 ≤ z → z ≤ h → |u (r,z)| ≤ D := by
  have hc : ContinuousOn u (Icc b c ×ˢ Icc 0 h) := by
    intro q hq
    exact (hu q (hb.trans_le hq.1.1)).continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max B 1,le_max_right ..,?_⟩
  intro r z hr hw hz hz'
  rw [← Real.norm_eq_abs]
  exact (hB (r,z) ⟨⟨hr,hw.le⟩,hz,hz'⟩).trans (le_max_left ..)

theorem finite {a h c : ℝ} (ha : 0 < a) (hah : a ≤ h) (hc : 0 < c) :
    ∃ u : M → ℝ, GreenPotential u a h c ∧
    ∀ b : ℝ, 0 < b → ∃ D : ℝ, 0 < D ∧ ∀ r z : ℝ,
      b ≤ r → r < c → 0 ≤ z → z ≤ h → |u (r,z)| ≤ D := by
  have hh := ha.trans_le hah
  obtain ⟨V,hv,ho,ht,hs⟩ := solve_wall hc hh (wall_defect a hc hh)
  let u := Images.solution a h + V
  have hu (q : M) (hq : 0 < q.1) : ContDiffAt ℝ ∞ u q :=
    (Images.solution_smooth a hh hq).add hv.smooth.contDiffAt
  have hw {r : ℝ} (h : c = 0 ∨ r < c) := h.resolve_left hc.ne'
  refine ⟨u,⟨ha,hah,hc.le,fun r z hr _ _ => hu (r,z) hr,
    fun _ z hr h _ => hv.add_laplace hh hr (hw h).le z,?_,?_,?_,?_,?_⟩,?_⟩
  · intro r z _ _ _
    simp only [u,Pi.add_apply,Images.solution_odd,ho,neg_add]
  · intro r hr _
    change fderiv ℝ (Images.solution a h + V) (r,h) (0,1) = 0
    rw [add_first _ (Images.solution_smooth a hh hr) hv.smooth.contDiffAt]
    exact (congrArg₂ (· + ·) (Images.insulated a hh hr) (ht r)).trans (zero_add _)
  · intro _ z _
    change fderiv ℝ (Images.solution a h + V) (c,z) (1,0) = 0
    rw [add_first _ (Images.solution_smooth a hh hc) hv.smooth.contDiffAt]
    change dr (Images.solution a h) (c,z) + dr V (c,z) = 0
    rw [hs,defect,add_neg_cancel]
  · obtain ⟨W,hw',he⟩ := hv.axis
    refine ⟨c/2,by positivity,Or.inr (by linarith),Images.remainder a h + W,?_,?_⟩
    · intro t z ht₀ _ hz hz'
      exact (Images.remainder_profile ha hah ht₀ ⟨hz,hz'⟩).smooth.add hw'.contDiffAt
    · intro r z hr hr' hz hz'
      rw [show u (r,z) = Images.solution a h (r,z) + V (r,z) from rfl,
        Images.source ha hah r ⟨hz,hz'⟩,he r z hr hr',Pi.add_apply,add_assoc]
  · intro b hb
    obtain ⟨D,hD,hb'⟩ := strip_bound (u := dr u)
      (fun q hq => (GreenPotential.radial (hu q hq)).continuousAt) c h b hb
    exact ⟨D,hD,fun r z hr w => hb' r z hr (hw w)⟩
  · intro b hb
    obtain ⟨D,hD,hb'⟩ := strip_bound (u := u) (fun q hq => (hu q hq).continuousAt) c h b hb
    exact ⟨D,zero_lt_one.trans_le hD,hb'⟩

theorem exists_potential (a h c : ℝ) (ha : 0 < a) (hah : a ≤ h) (hc : 0 ≤ c) :
    ∃ u : M → ℝ, GreenPotential u a h c ∧
    ∀ b : ℝ, 0 < b → ∃ D : ℝ, 0 < D ∧ ∀ r z : ℝ,
      b ≤ r → (c = 0 ∨ r < c) → 0 ≤ z → z ≤ h → |u (r,z)| ≤ D := by
  rcases hc.eq_or_lt with e|hc₀
  · subst c
    obtain ⟨u,hu,_,hb⟩ := Images.exists_slab a h ha hah
    refine ⟨u,hu,fun b h₀ => ?_⟩
    obtain ⟨D,hD,he⟩ := hb b h₀
    exact ⟨D,hD,fun r z hr _ => he r z hr⟩
  · obtain ⟨u,hu,hb⟩ := finite ha hah hc₀
    refine ⟨u,hu,fun b h₀ => ?_⟩
    obtain ⟨D,hD,he⟩ := hb b h₀
    exact ⟨D,hD,fun r z hr hw => he r z hr (hw.resolve_left hc₀.ne')⟩

end Nobili.Vessel
