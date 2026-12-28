module

public import NobiliProofs.Nobili.Current

@[expose] public section

/-! Uniform estimates from the point source remainder. -/

open Filter Topology
open scoped ContDiff
noncomputable section
namespace Nobili

/-- Here s is the squared transverse radius. The doubled pole occurs only
on the side d ≤ 0. The small quantity on either side is controlled by
1 - |d/R| ≤ 1 - (d/R)². -/
private theorem poleBounds {s d R m : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hR2 : R ^ 2 = s + d ^ 2) (hm : m = 1 ∨ m = 2 ∧ d ≤ 0) :
    0 ≤ m * (1 + d / R) ∧ m * (1 + d / R) ≤ 2 ∧
    (0 < d → 2 - m * (1 + d / R) ≤ s * (1 / R ^ 2)) ∧
    (d ≤ 0 → m * (1 + d / R) ≤ 2 * s * (1 / R ^ 2)) := by
  have hsum : (d / R) ^ 2 + s * (1 / R ^ 2) = 1 := by
    rw [div_pow, mul_one_div, ← add_div, add_comm (d ^ 2), ← hR2,
      div_self (pow_ne_zero _ hR.ne')]
  have ht : |d / R| ≤ 1 := by
    apply (sq_le_one_iff_abs_le_one _).mp
    linarith only [hsum, show 0 ≤ s * (1 / R ^ 2) by positivity]
  have hsmall : 1 - |d / R| ≤ s * (1 / R ^ 2) := by
    have hu := sq_le (abs_nonneg _) ht
    rw [sq_abs] at hu
    linarith only [hu, hsum]
  obtain ⟨hl, hr⟩ := abs_le.mp ht
  rcases hm with rfl | ⟨rfl, hd⟩
  · rw [one_mul]
    refine ⟨by linarith only [hl], by linarith only [hr], ?_, ?_⟩
    · intro hd
      rw [abs_of_pos (div_pos hd hR)] at hsmall
      linarith only [hsmall]
    · intro hd
      rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hd hR.le)] at hsmall
      linarith only [hl, hsmall]
  · have ht0 := div_nonpos_of_nonpos_of_nonneg hd hR.le
    rw [abs_of_nonpos ht0] at hsmall
    exact ⟨by linarith only [hl], by linarith only [ht0],
      fun hd' => (hd'.not_ge hd).elim, fun _ => by linarith only [hsmall]⟩

/-- Combine the pole estimates with the two sides of the remainder
inequality before cancelling the strictly positive squared radius. -/
private theorem offAxisBounds {H : E → ℝ} {a h c C : ℝ} {P : E}
    (hC : 0 ≤ C) (hi : innerCyl h c P) (hx : P.1 ≠ 0)
    (he : |stream H P - poleStream a h P| ≤ C * ‖P.1‖ ^ 2) :
    (-C ≤ H P ∧ -C ≤ 1 / ‖P.1‖ ^ 2 - H P) ∧
    (0 < |P.2| - a → H P ≤ C + 1 / (‖P.1‖ ^ 2 + (|P.2| - a) ^ 2)) ∧
    (|P.2| - a ≤ 0 → 1 / ‖P.1‖ ^ 2 - H P ≤ C + 1 / (‖P.1‖ ^ 2 + (|P.2| - a) ^ 2)) := by
  have hm : (if a = h then (2 : ℝ) else 1) = 1 ∨
      (if a = h then (2 : ℝ) else 1) = 2 ∧ |P.2| - a ≤ 0 := by
    by_cases ha : a = h
    · exact Or.inr ⟨ite_eq_left ha, sub_nonpos.mpr (hi.1.le.trans_eq ha.symm)⟩
    · exact Or.inl (ite_eq_right ha)
  have hs := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hS := add_pos_of_pos_of_nonneg hs (sq_nonneg (|P.2| - a))
  obtain ⟨hp0, hp2, hup, hdown⟩ :=
    poleBounds hs (Real.sqrt_pos.mpr hS) (Real.sq_sqrt hS.le) hm
  rw [Real.sq_sqrt hS.le] at hup hdown
  unfold stream poleStream at he
  obtain ⟨hlo, hhi⟩ := abs_le.mp he
  have hCs := mul_nonneg hC hs.le
  have hinv := mul_one_div_cancel hs.ne'
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ hs).mp
    linarith only [hhi, hp2, hCs]
  · apply (mul_le_mul_iff_right₀ hs).mp
    linarith only [hlo, hp0, hCs, hinv]
  · intro hd
    apply (mul_le_mul_iff_right₀ hs).mp
    linarith only [hlo, hup hd, hp2, hCs]
  · intro hd
    apply (mul_le_mul_iff_right₀ hs).mp
    linarith only [hhi, hdown hd, hCs, hinv]

theorem Current.coarse {U H : E → ℝ} {a h c : ℝ} (p : Current U H a h c) :
    ∃ k : ℝ, 1 ≤ k ∧ ∀ P, innerCyl h c P → P.1 ≠ 0 →
      -k ≤ H P ∧ -k ≤ 1 / ‖P.1‖^2 - H P := by
  obtain ⟨C, hC, he⟩ := p.remainder
  refine ⟨C, hC, fun P hi hx => ?_⟩
  exact (offAxisBounds (zero_le_one.trans hC) hi hx (he P hi hx)).1

private theorem reflectedDistance (a : ℝ) (P : E) :
    1 / (‖P.1‖ ^ 2 + (|P.2| - a) ^ 2) ≤ 1 / rad a P ^ 2 + 1 / rad (-a) P ^ 2 := by
  have hr (b : ℝ) : rad b P ^ 2 = ‖P.1‖ ^ 2 + (P.2 - b) ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [hr, hr]
  rcases le_total 0 P.2 with hz | hz
  · rw [abs_of_nonneg hz]
    exact le_add_of_nonneg_right (by positivity)
  · rw [abs_of_nonpos hz, show (-P.2 - a) ^ 2 = (P.2 - -a) ^ 2 by ring]
    exact le_add_of_nonneg_left (by positivity)

/-- Approach a regular axis point at fixed height. The open cylinder
contains a tail of the line even when there is a finite radial wall. -/
private theorem extendHeightBound {a h c B : ℝ} {H : E → ℝ}
    (hc : ∀ P, ¬seg a P → ContinuousAt H P)
    (hb : ∀ P, innerCyl h c P → P.1 ≠ 0 → (max 0 (|P.2| - a)) ^ 2 * H P ≤ B)
    (P : E) (hp : reg a h c P) : (max 0 (|P.2| - a)) ^ 2 * H P ≤ B := by
  by_cases hx : P.1 = 0
  · have hl : Tendsto (line P (some 0)) (𝓝[>] (0 : ℝ)) (𝓝 P) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa only [line_zero] using (line_cont P (some 0)).tendsto 0
    have hi : ∀ᶠ t in 𝓝[>] (0 : ℝ), innerCyl h c (line P (some 0) t) :=
      hl.eventually ((inner_open h c).eventually_mem hp.1)
    apply le_of_tendsto (((hc P hp.2).tendsto.comp hl).const_mul ((max 0 (|P.2| - a)) ^ 2))
    filter_upwards [hi, eventually_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    have hxt : (line P (some 0) t).1 ≠ 0 := by
      change P.1 + t • (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) ≠ 0
      rw [hx, zero_add]
      exact smul_ne_zero ht0.ne' (by simp)
    have hz : (line P (some 0) t).2 = P.2 := by
      change P.2 + t • (0 : ℝ) = P.2
      rw [smul_zero, add_zero]
    have ht' := hb _ ht hxt
    rw [hz] at ht'
    exact ht'
  · exact hb P hp.1 hx

theorem Current.growth {U H : E → ℝ} {a h c : ℝ} (p : Current U H a h c) :
    ∃ k : ℝ, 1 ≤ k ∧
    (∀ P, reg a h c P → (max 0 (|P.2| - a)) ^ 2 * H P ≤ k ^ 2) ∧
    (∀ P, reg a h c P → |P.2| ≤ a →
      1 / ‖P.1‖ ^ 2 - H P ≤ k * (1 + 1 / rad a P ^ 2 + 1 / rad (-a) P ^ 2)) := by
  obtain ⟨C, hC, he⟩ := p.remainder
  have hC0 := zero_le_one.trans hC
  let k := C + C * h ^ 2
  have hCk : C ≤ k := le_add_of_nonneg_right (mul_nonneg hC0 (sq_nonneg _))
  have hk := hC.trans hCk
  refine ⟨k, hk, extendHeightBound p.cont ?_, ?_⟩
  · intro P hi hx
    rcases le_or_gt (|P.2| - a) 0 with hd | hd
    · rw [max_eq_left hd, zero_pow two_ne_zero, zero_mul]
      exact sq_nonneg _
    rw [max_eq_right hd.le]
    have hu := (offAxisBounds hC0 hi hx (he P hi hx)).2.1 hd
    have hdh : |P.2| - a ≤ h := (sub_le_self _ p.height.le).trans hi.1.le
    have hd2 := (sq_le_sq₀ hd.le (hd.le.trans hdh)).mpr hdh
    have hratio : (|P.2| - a) ^ 2 * (1 / (‖P.1‖ ^ 2 + (|P.2| - a) ^ 2)) ≤ 1 := by
      rw [mul_one_div]
      exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
    calc
      _ ≤ (|P.2| - a) ^ 2 * (C + 1 / (‖P.1‖ ^ 2 + (|P.2| - a) ^ 2)) :=
        mul_le_mul_of_nonneg_left hu (sq_nonneg _)
      _ ≤ C * h ^ 2 + 1 := by
        rw [mul_add, mul_comm _ C]
        exact add_le_add (mul_le_mul_of_nonneg_left hd2 hC0) hratio
      _ ≤ k := by rw [add_comm]; exact add_le_add_left hC _
      _ ≤ k ^ 2 := le_self_pow₀ hk two_ne_zero
  · intro P hp hz
    have hx : P.1 ≠ 0 := fun hx => hp.2 ⟨hx, hz⟩
    have hu := (offAxisBounds hC0 hp.1 hx (he P hp.1 hx)).2.2 (sub_nonpos.mpr hz)
    refine hu.trans ?_
    rw [add_assoc, mul_add, mul_one]
    exact add_le_add hCk ((reflectedDistance a P).trans
      (le_mul_of_one_le_left (by positivity) hk))

end Nobili
