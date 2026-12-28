module

public import NobiliProofs.Field.Derivatives

@[expose] public section

/-!
# Reflection and the constant exterior value

The grounded plate gives odd horizontal flux. The upper and lower faces
have identical stream value. The insulating side has that same value.
-/

open Filter Topology Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace Nobili.GreenPotential

variable {u : M → ℝ} {a h c r z : ℝ}

theorem positive (p : GreenPotential u a h c) : 0 < h := p.height.trans_le p.top

theorem side_nhds (hr : 0 < r) (hw : c = 0 ∨ r < c) :
    ∀ᶠ x in 𝓝 r, 0 < x ∧ (c = 0 ∨ x < c) := by
  rcases hw with hw|hw
  · filter_upwards [lt_mem_nhds hr] with x hx using ⟨hx,Or.inl hw⟩
  · filter_upwards [lt_mem_nhds hr,gt_mem_nhds hw] with x hx hx' using ⟨hx,Or.inr hx'⟩

theorem odd_flux (p : GreenPotential u a h c) (hr : 0 < r) (hw : c = 0 ∨ r < c)
    (hz : |z| ≤ h) : dr u (r,-z) = -dr u (r,z) := by
  have he : (fun x => u (x,-z)) =ᶠ[𝓝 r] (fun x => -u (x,z)) := by
    filter_upwards [side_nhds hr hw] with x hx using p.grounded x z hx.1 hx.2 hz
  have h₁ := along_r (p.regular r (-z) hr (weak_side hw) (by rwa [abs_neg]))
  have h₂ := along_r (p.regular r z hr (weak_side hw) hz)
  exact h₁.unique (h₂.neg.congr_of_eventuallyEq he)

theorem reflect_raw (p : GreenPotential u a h c) (hr : 0 < r) (hw : c = 0 ∨ r < c)
    (hz : |z| ≤ h) : raw u h (r,-z) = raw u h (r,z) := by
  let f (t : ℝ) := r * dr u (r,t)
  have h₀ : |(0:ℝ)| ≤ h := by rw [abs_zero]; exact p.positive.le
  have h₁ : |h| ≤ h := by rw [abs_of_pos p.positive]
  have h₂ : |-z| ≤ h := by rwa [abs_neg]
  have he : (∫ t in (0:ℝ)..z, f (-t)) = ∫ t in (0:ℝ)..z, -f t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have hband : t ∈ Icc (-h) h :=
      ordConnected_Icc.uIcc_subset (abs_le.mp h₀) (abs_le.mp hz) ht
    change r * dr u (r,-t) = -(r * dr u (r,t))
    rw [p.odd_flux hr hw (abs_le.mpr hband),mul_neg]
  rw [intervalIntegral.integral_comp_neg,neg_zero,intervalIntegral.integral_neg] at he
  have he' : (∫ t in -z..0, f t) = ∫ t in z..0, f t :=
    he.trans (intervalIntegral.integral_symm (0:ℝ) z).symm
  have hi : IntervalIntegrable f volume 0 h := p.column_int hr (weak_side hw) h₀ h₁
  change 2 + (∫ t in -z..h, f t) = 2 + (∫ t in z..h, f t)
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (p.column_int hr (weak_side hw) h₂ h₀) hi,
    ← intervalIntegral.integral_add_adjacent_intervals
      (p.column_int hr (weak_side hw) hz h₀) hi,he']

theorem reflected (p : GreenPotential u a h c) (hr : 0 < r) (z : ℝ) :
    normalized u h c (r,-z) = normalized u h c (r,z) := by
  simp only [normalized,abs_neg]
  split
  · next hi => exact p.reflect_raw hr hi.2 hi.1.le
  · rfl

theorem edge (p : GreenPotential u a h c) (hc : 0 < c) (hz : |z| ≤ h) :
    raw u h (c,z) = 2 := by
  have he : (∫ t in z..h, c * dr u (c,t)) = ∫ _ in z..h, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le ((le_abs_self z).trans hz)] at ht
    change c * dr u (c,t) = 0
    rw [p.side hc t (band hz ht),mul_zero]
  change 2 + (∫ t in z..h, c * dr u (c,t)) = 2
  rw [he,intervalIntegral.integral_zero,add_zero]

theorem flat (u : M → ℝ) (r h : ℝ) : raw u h (r,h) = 2 := by simp [raw]

theorem boundary (p : GreenPotential u a h c) (hr : 0 < r) (hw : c = 0 ∨ r ≤ c)
    (hz : |z| ≤ h) (he : ¬(|z| < h ∧ (c = 0 ∨ r < c))) : raw u h (r,z) = 2 := by
  by_cases hc : r = c
  · subst r
    exact p.edge hr hz
  have hw' := hw.imp_right (fun hrc => lt_of_le_of_ne hrc hc)
  have ht := hz.eq_or_lt.resolve_right (fun hlt => he ⟨hlt,hw'⟩)
  rcases le_total 0 z with hn|hn
  · rw [abs_of_nonneg hn] at ht
    rw [ht,flat]
  · rw [abs_of_nonpos hn] at ht
    rw [← p.reflect_raw hr hw' hz,ht,flat]

theorem equal_raw (hr : 0 < r) (hw : c = 0 ∨ r < c) (hz : |z| < h) :
    normalized u h c (r,z) = raw u h (r,z) :=
  (interior (u := u) (P := (r,z)) (h := h) (c := c) ⟨hr,hz,hw⟩).self_of_nhds

theorem extend_closed (p : GreenPotential u a h c) (hr : 0 < r) (hw : c = 0 ∨ r ≤ c)
    (hz : |z| ≤ h) : normalized u h c (r,z) = raw u h (r,z) := by
  unfold normalized
  split
  · rfl
  · next he => exact (p.boundary hr hw hz he).symm

theorem outside {P : M} (hp : 0 < P.1) (hi : ¬liquid h c P) :
    normalized u h c P = 2 :=
  ite_eq_right (fun h' => hi ⟨hp,h'⟩)

theorem continuity (p : GreenPotential u a h c) {P : M} (hp : 0 < P.1) :
    ContinuousAt (normalized u h c) P := by
  rcases P with ⟨r,z⟩
  change 0 < r at hp
  by_cases hi : liquid h c (r,z)
  · exact (p.raw_smooth hp (weak_side hi.2.2) hi.2.1.le).continuousAt.congr
      (interior hi).symm
  have he := outside (u := u) hp hi
  apply tendsto_nhds.mpr
  intro s ho hs
  rw [he] at hs
  change ∀ᶠ y in 𝓝 (r,z), normalized u h c y ∈ s
  by_cases hz : |z| ≤ h
  · by_cases hw : c = 0 ∨ r ≤ c
    · have hb := p.boundary hp hw hz (fun h' => hi ⟨hp,h'⟩)
      have h₁ := (p.raw_smooth hp hw hz).continuousAt.eventually
        (ho.mem_nhds (show raw u h (r,z) ∈ s from hb.symm ▸ hs))
      filter_upwards [h₁] with y hy
      unfold normalized
      split
      · exact hy
      · exact hs
    · push Not at hw
      have h₁ : ∀ᶠ y : M in 𝓝 (r,z), c < y.1 :=
        continuous_fst.continuousAt.eventually (lt_mem_nhds hw.2)
      filter_upwards [h₁] with y hy
      rw [normalized,ite_eq_right (fun h' => (h'.2.resolve_left hw.1).not_ge hy.le)]
      exact hs
  · have h₁ : ∀ᶠ y : M in 𝓝 (r,z), h < |y.2| :=
      continuous_snd.abs.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hz))
    filter_upwards [h₁] with y hy
    rw [normalized,ite_eq_right (fun h' => h'.1.not_ge hy.le)]
    exact hs

end Nobili.GreenPotential
