module

public import NobiliProofs.Nobili.Base

@[expose] public section

/-! A compact truncated epigraph. At the two surface poles only lower
semicontinuity of the unperturbed cost is required. -/

open Filter Set Topology
noncomputable section
namespace Nobili

variable {a h c ε k L : ℝ} {P : E} {H : E → ℝ}

theorem rad_cont (a : ℝ) : Continuous (rad a) := by
  unfold rad
  fun_prop

theorem rad_pos {z : ℝ} (hz : |z| ≤ a) (hn : ¬ seg a P) : 0 < rad z P := by
  apply Real.sqrt_pos.mpr
  by_cases hx : P.1 = 0
  · have hv : P.2 - z ≠ 0 := by
      intro hf
      exact hn ⟨hx, (sub_eq_zero.mp hf).symm ▸ hz⟩
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hx)) (sq_nonneg _)

theorem barrier_cont (ha : 0 < a) (hn : ¬ seg a P) (h : ℝ) :
    ContinuousAt (barrier a h) P := by
  have hp := (rad_pos (abs_of_pos ha).le hn).ne'
  have hm := (rad_pos (show |-a| ≤ a by rw [abs_neg, abs_of_pos ha]) hn).ne'
  unfold barrier
  exact ((continuousAt_const.sub (continuous_snd.continuousAt.pow 2)).add
    (continuousAt_const.div ((rad_cont a).continuousAt.pow 3) (pow_ne_zero _ hp))).add
      (continuousAt_const.div ((rad_cont (-a)).continuousAt.pow 3) (pow_ne_zero _ hm))

theorem barrier_ge (hp : reg a h c P) : 1 ≤ barrier a h P := by
  have hz : P.2 ^ 2 ≤ h ^ 2 := by
    rw [← sq_abs P.2]
    exact pow_le_pow_left₀ (abs_nonneg _) hp.1.1.le 2
  have hr : ∀ z, 0 ≤ 1 / rad z P ^ 3 :=
    fun z => one_div_nonneg.mpr (pow_nonneg (Real.sqrt_nonneg _) _)
  unfold barrier
  linarith [hr a, hr (-a)]

theorem pert_bound (p : Profile H a h c) (he : 0 < ε) (hp : reg a h c P) :
    ε ≤ pert H a h ε P := by
  unfold pert
  exact le_add_of_nonneg_of_le (mul_nonneg (by linarith) (p.pos P hp).le)
    (le_mul_of_one_le_right he.le (barrier_ge hp))

theorem pert_pos (p : Profile H a h c) (he : 0 < ε) (hp : reg a h c P) :
    0 < pert H a h ε P := he.trans_le (pert_bound p he hp)

theorem pert_cont (p : Profile H a h c) (hp : reg a h c P) (ε : ℝ) :
    ContinuousAt (pert H a h ε) P :=
  (continuousAt_const.mul (p.cont P hp.2)).add
    (continuousAt_const.mul (barrier_cont p.height hp.2 h))

theorem value_cont (hp : reg a h c P) (hc : ContinuousAt H P) (hh : 0 < H P) :
    ContinuousAt (value H a) P := by
  have h₁ : ContinuousAt (cost H) P := hc.sqrt.inv₀ (Real.sqrt_pos.mpr hh).ne'
  apply h₁.congr
  exact ((reg_open a h c).eventually_mem hp).mono
    (fun _ hr => (value_reg H (show reg a h c _ from hr)).symm)

theorem pert_cap (p : Profile H a h c) (he : 0 < ε) (b : body a h c P) :
    value (pert H a h ε) a P ≤ (Real.sqrt ε)⁻¹ := by
  rcases b with hs | hr
  · rw [value_seg _ hs]
    positivity
  · rw [value_reg _ hr, cost, ← one_div, ← one_div]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr he)
      (Real.sqrt_le_sqrt (pert_bound p he hr))

abbrev EndPt := E × ℝ

def truncated (H : E → ℝ) (a L : ℝ) : Set EndPt :=
  {z | epi H a z.1 z.2 ∧ z.2 ≤ L}

theorem closed_epi (p : Profile H a h c) :
    IsClosed {z : EndPt | epi H a z.1 z.2} := by
  have step : IsClosed {z : EndPt | seg a z.1 ∨ 1 ≤ z.2 ^ 2 * H z.1} := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    change ¬ (seg a z.1 ∨ 1 ≤ z.2 ^ 2 * H z.1) at hz
    have hn := not_or.mp hz
    have hc : ContinuousAt (fun x : EndPt => x.2 ^ 2 * H x.1) z :=
      (continuous_snd.continuousAt.pow _).mul ((p.cont z.1 hn.1).comp continuous_fst.continuousAt)
    have hs := ((seg_closed a).preimage (continuous_fst : Continuous fun z : EndPt => z.1))
    have hns : ∀ᶠ x : EndPt in 𝓝 z, ¬ seg a x.1 := hs.isOpen_compl.eventually_mem hn.1
    have hg : ∀ᶠ x : EndPt in 𝓝 z, x.2 ^ 2 * H x.1 < 1 :=
      hc.eventually_lt continuousAt_const (lt_of_not_ge hn.2)
    exact (hns.and hg).mono (fun x hx => not_or.mpr ⟨hx.1, not_le_of_gt hx.2⟩)
  exact (isClosed_le continuous_const continuous_snd).inter step

theorem compact_truncated (p : Profile H a h c) (L : ℝ) :
    IsCompact (truncated H a L) := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨(closed_epi p).inter (isClosed_le continuous_snd continuous_const), ?_⟩
  apply (Metric.isBounded_iff_subset_closedBall (0 : EndPt)).mpr
  refine ⟨max L h, ?_⟩
  intro z hz
  rcases (show epi H a z.1 z.2 ∧ z.2 ≤ L from hz) with ⟨e, hl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg e.1]
  have ht := hl.trans (le_max_left L h)
  exact max_le (max_le ((e.radius p).trans ht)
    (((e.body_mem p).bound_z p.top).trans (le_max_right L h))) ht

/-- A single estimate controls both the diagonal and continuity of the
regularized function at the singular segment. -/
def SmallBound (J : E → ℝ) (a h c k δ : ℝ) : Prop :=
  ∀ (M : E) (D : ℝ), reg a h c M → 0 < D → D ≤ δ →
    ‖M.1‖ ≤ D → |M.2| ≤ a + k * D → 1 ≤ D ^ 2 * J M

theorem pert_cont_body {δ : ℝ} (p : Profile H a h c) (he : 0 < ε)
    (hk : 1 ≤ k) (hs : 0 < δ) (hsb : SmallBound (pert H a h ε) a h c k δ) :
    ContinuousOn (value (pert H a h ε) a) {P | body a h c P} := by
  intro P hP
  rcases (show body a h c P from hP) with hx | hr
  · rw [ContinuousWithinAt, value_seg _ hx]
    apply tendsto_order.mpr
    constructor
    · intro b hb
      exact Eventually.of_forall (fun t => hb.trans_le (value_nonneg _ _ _))
    · intro b hb
      let d := min (b / 2) δ
      have hd : 0 < d := lt_min (by linarith) hs
      have hdb : d < b := (min_le_left _ _).trans_lt (by linarith)
      have hr' : ‖P.1‖ < d := by simpa [hx.1] using hd
      have hz' : |P.2| < a + k * d := by
        have := mul_pos (show 0 < k by linarith) hd
        linarith [hx.2]
      have evr : ∀ᶠ X : E in 𝓝 P, ‖X.1‖ < d :=
        continuous_fst.norm.continuousAt.eventually_lt continuousAt_const hr'
      have evz : ∀ᶠ X : E in 𝓝 P, |X.2| < a + k * d :=
        continuous_snd.abs.continuousAt.eventually_lt continuousAt_const hz'
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds evr,
        mem_nhdsWithin_of_mem_nhds evz] with X hX h₁ h₂
      rcases (show body a h c X from hX) with xs | xr
      · simpa only [value_seg _ xs] using hb
      · rw [value_reg _ xr]
        exact ((cost_le (pert_pos p he xr) hd.le).mpr
          (hsb X d xr hd (min_le_right _ _) h₁.le h₂.le)).trans_lt hdb
  · exact (value_cont hr (pert_cont p hr ε) (pert_pos p he hr)).continuousWithinAt

end Nobili
