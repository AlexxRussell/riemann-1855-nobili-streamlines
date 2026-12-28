module

public import NobiliProofs.Nobili.Compact

@[expose] public section

/-! A violation of the comparison yields an actual contact point. -/

open Filter Topology Set
noncomputable section
namespace Nobili

def Contact (H J : E → ℝ) (a h c : ℝ) (P Q : E) (μ : ℝ) : Prop :=
  body a h c P ∧ body a h c Q ∧ reg a h c (mid P Q) ∧
  1 < μ ∧ 0 < mean (value H a P) (value H a Q) ∧
  value J a (mid P Q) = μ * mean (value H a P) (value H a Q) ∧
  ∀ X Y, body a h c X → body a h c Y →
    value J a (mid X Y) ≤ μ * mean (value H a X) (value H a Y)

variable {a h c ε k δ u v : ℝ} {P Q : E} {H : E → ℝ}

theorem mean_mono {x y : ℝ} (hx : x ≤ u) (hy : y ≤ v) : mean x y ≤ mean u v := by
  unfold mean
  linarith

theorem mean_nn (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ mean u v :=
  div_nonneg (add_nonneg hu hv) (by norm_num)

theorem mean_pos (x : epi H a P u) (y : epi H a Q v)
    (hr : reg a h c (mid P Q)) : 0 < mean u v := by
  have zero_seg : ∀ {Z : E} {s : ℝ}, epi H a Z s → s ≤ 0 → seg a Z := by
    intro Z s e hs
    have he := le_antisymm hs e.1
    rcases e.2 with hz | hc
    · exact hz
    · simp [he] at hc
      linarith
  by_contra! hn
  unfold mean at hn
  exact hr.2 (mid_seg (zero_seg x (by linarith [y.1])) (zero_seg y (by linarith [x.1])))

theorem small_pair (p : Profile H a h c) (he : 0 < ε)
    (hk : 1 ≤ k) (hg : ∀ X, reg a h c X → (max 0 (|X.2| - a)) ^ 2 * H X ≤ k ^ 2)
    (hsb : SmallBound (pert H a h ε) a h c k δ)
    (x : epi H a P u) (y : epi H a Q v) (hd : mean u v ≤ δ) :
    value (pert H a h ε) a (mid P Q) ≤ mean u v := by
  rcases mid_body p (x.body_mem p) (y.body_mem p) with hs | hr
  · rw [value_seg _ hs]
    exact mean_nn x.1 y.1
  have hpos := mean_pos x y hr
  rw [value_reg _ hr]
  apply (cost_le (pert_pos p he hr) hpos.le).mpr
  apply hsb _ _ hr hpos hd
  · exact (mid_rad P Q).trans (mean_mono (x.radius p) (y.radius p))
  · refine (mid_height P Q).trans ?_
    have l := x.vertical p hk hg
    have r := y.vertical p hk hg
    unfold mean
    linarith

def ratio (J : E → ℝ) (a δ : ℝ) (z : EndPt × EndPt) : ℝ :=
  value J a (mid z.1.1 z.2.1) / max δ (mean z.1.2 z.2.2)

theorem max_ratio {L : ℝ} {J : E → ℝ} (p : Profile H a h c)
    (hs : 0 < δ) (hc : ContinuousOn (value J a) {P | body a h c P})
    (hx : (P,u) ∈ truncated H a L) (hy : (Q,v) ∈ truncated H a L) :
    ∃ z ∈ (truncated H a L) ×ˢ (truncated H a L),
      IsMaxOn (ratio J a δ) ((truncated H a L) ×ˢ (truncated H a L)) z := by
  have ht := compact_truncated p L
  apply (ht.prod ht).exists_isMaxOn ⟨((P,u),(Q,v)), hx, hy⟩
  have ha : Continuous (fun z : EndPt × EndPt => mid z.1.1 z.2.1) :=
    mid_cont.comp (continuous_fst.fst.prodMk continuous_snd.fst)
  have hb : Continuous (fun z : EndPt × EndPt => max δ (mean z.1.2 z.2.2)) := by
    unfold mean
    fun_prop
  apply ContinuousOn.div _ hb.continuousOn (fun z _ => (hs.trans_le (le_max_left _ _)).ne')
  exact hc.comp ha.continuousOn (fun z hz =>
    mid_body p (epi.body_mem hz.1.1 p) (epi.body_mem hz.2.1 p))

theorem attainment (p : Profile H a h c) (he : 0 < ε) (hk : 1 ≤ k)
    (hg : ∀ X, reg a h c X → (max 0 (|X.2| - a)) ^ 2 * H X ≤ k ^ 2)
    (hs : 0 < δ) (hsb : SmallBound (pert H a h ε) a h c k δ)
    (x : body a h c P) (y : body a h c Q)
    (bad : mean (value H a P) (value H a Q) < value (pert H a h ε) a (mid P Q)) :
    ∃ X Y μ, Contact H (pert H a h ε) a h c X Y μ := by
  let J := pert H a h ε
  let L := 2 * (Real.sqrt ε)⁻¹
  have cutoff : ∀ {X Y : E} {r s : ℝ}, epi H a X r → epi H a Y s →
      mean r s < value J a (mid X Y) → δ < mean r s ∧
      (X,r) ∈ truncated H a L ∧ (Y,s) ∈ truncated H a L := by
    intro X Y r s xr ys hbad
    have ub := pert_cap p he (mid_body p (xr.body_mem p) (ys.body_mem p))
    have hn := hbad.trans_le ub
    refine ⟨lt_of_not_ge (fun hd => hbad.not_ge (small_pair p he hk hg hsb xr ys hd)),
      ⟨xr, ?_⟩, ⟨ys, ?_⟩⟩ <;> change _ ≤ 2 * (Real.sqrt ε)⁻¹ <;>
      unfold mean at hn <;> linarith [xr.1, ys.1]
  obtain ⟨hD, hx, hy⟩ := cutoff (value_epi p x) (value_epi p y) bad
  obtain ⟨⟨⟨X,r⟩, ⟨Y,s⟩⟩, hz, hmax⟩ :=
    max_ratio p hs (pert_cont_body p he hk hs hsb) hx hy
  have ex : epi H a X r := hz.1.1
  have ey : epi H a Y s := hz.2.1
  have bx := ex.body_mem p
  have byy := ey.body_mem p
  let μ := ratio J a δ ((X,r),(Y,s))
  have hm : 1 < μ := by
    have hle : ratio J a δ ((P, value H a P),(Q, value H a Q)) ≤ μ := hmax ⟨hx,hy⟩
    refine lt_of_lt_of_le ?_ hle
    change 1 < value J a (mid P Q) / max δ (mean (value H a P) (value H a Q))
    rw [max_eq_right hD.le, one_lt_div (hs.trans hD)]
    exact bad
  have hp : 0 < μ := zero_lt_one.trans hm
  have full : ∀ A B, body a h c A → body a h c B →
      value J a (mid A B) ≤ μ * mean (value H a A) (value H a B) := by
    intro A B ba bb
    by_cases hb : mean (value H a A) (value H a B) < value J a (mid A B)
    · obtain ⟨hd, ha, hbb⟩ := cutoff (value_epi p ba) (value_epi p bb) hb
      have hle : ratio J a δ ((A, value H a A),(B, value H a B)) ≤ μ := hmax ⟨ha, hbb⟩
      change value J a (mid A B) / max δ (mean (value H a A) (value H a B)) ≤ μ at hle
      rw [max_eq_right hd.le] at hle
      exact (div_le_iff₀ (hs.trans hd)).mp hle
    · exact (le_of_not_gt hb).trans
        (le_mul_of_one_le_left (mean_nn (value_nonneg _ _ _) (value_nonneg _ _ _)) hm.le)
  have hd : 0 < max δ (mean r s) := hs.trans_le (le_max_left _ _)
  have eq : value J a (mid X Y) = μ * max δ (mean r s) :=
    (div_mul_cancel₀ _ hd.ne').symm
  have br : reg a h c (mid X Y) := by
    rcases mid_body p bx byy with hs' | hr
    · exact False.elim ((mul_pos hp hd).ne ((value_seg J hs').symm.trans eq))
    · exact hr
  refine ⟨X, Y, μ, bx, byy, br, hm, mean_pos (value_epi p bx) (value_epi p byy) br,
    le_antisymm (full X Y bx byy) ?_, full⟩
  exact (mul_le_mul_of_nonneg_left
    ((mean_mono (ex.minimal p) (ey.minimal p)).trans (le_max_right δ _)) hp.le).trans_eq eq.symm

end Nobili
