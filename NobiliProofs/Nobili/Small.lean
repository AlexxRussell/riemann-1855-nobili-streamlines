module

public import NobiliProofs.Nobili.Defs

@[expose] public section

open Filter Topology
noncomputable section
namespace Nobili

/-- At a small radius the cubic term suffices. At a large radius the square
term itself is uniformly bounded. -/
private theorem absorb_endpoint {C ε R : ℝ} (hC : 0 < C) (hp : 0 < ε) (hR : 0 < R) :
    C * (1 / R ^ 2) ≤ ε * (1 / R ^ 3) + C ^ 3 / ε ^ 2 := by
  rw [mul_one_div, mul_one_div]
  rcases le_total (C * R) ε with h | h
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [div_le_div_iff₀ (pow_pos hR _) (pow_pos hR _)]
    calc
      C * R ^ 3 = C * R * R ^ 2 := by ring
      _ ≤ ε * R ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg R)
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [div_le_div_iff₀ (pow_pos hR _) (pow_pos hp _)]
    calc
      C * ε ^ 2 ≤ C * (C * R) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h 2) hC.le
      _ = C ^ 3 * R ^ 2 := by ring

/-- Outside the segment's axial range the axial gap is strictly positive,
even when the transverse coordinate vanishes. -/
private theorem near_endpoint {a k D : ℝ} {M : E} (hz : a < |M.2|)
    (hr : ‖M.1‖ ≤ D) (hu : |M.2| ≤ a + k * D) :
    ∃ t : ℝ, (t = a ∨ t = -a) ∧ 0 < rad t M ∧ rad t M ≤ (1 + k) * D := by
  obtain ⟨t, ht, he⟩ : ∃ t : ℝ, (t = a ∨ t = -a) ∧ (M.2 - t) ^ 2 = (|M.2| - a) ^ 2 := by
    rcases le_total 0 M.2 with h | h
    · exact ⟨a, Or.inl rfl, by rw [abs_of_nonneg h]⟩
    · exact ⟨-a, Or.inr rfl, by rw [abs_of_nonpos h]; ring⟩
  have hgap : 0 < |M.2| - a := sub_pos.mpr hz
  have hbound : |M.2| - a ≤ k * D := by linarith only [hu]
  have hD := (norm_nonneg M.1).trans hr
  have hkD := hgap.le.trans hbound
  refine ⟨t, ht, ?_⟩
  unfold rad
  rw [he, add_mul, one_mul]
  refine ⟨Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hgap 2)),
    Real.sqrt_le_iff.mpr ⟨add_nonneg hD hkD, ?_⟩⟩
  calc
    ‖M.1‖ ^ 2 + (|M.2| - a) ^ 2 ≤ D ^ 2 + (k * D) ^ 2 :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) hr 2) (pow_le_pow_left₀ hgap.le hbound 2)
    _ ≤ (D + k * D) ^ 2 := by
      rw [add_sq]
      exact add_le_add (le_add_of_nonneg_right (mul_nonneg (by positivity) hkD)) le_rfl

/-- On the middle interval both endpoint losses can be absorbed uniformly. -/
private theorem middle_bound {H : E → ℝ} {a h ε C : ℝ} {M : E}
    (hp : 0 < ε) (hC : 0 < C) (hr : 0 < ‖M.1‖)
    (hb : 0 ≤ 1 + h ^ 2 - M.2 ^ 2)
    (hd : (1 + ε) * (1 / ‖M.1‖ ^ 2 - H M) ≤
      C * (1 + 1 / rad a M ^ 2 + 1 / rad (-a) M ^ 2)) :
    (1 + ε) * (1 / ‖M.1‖ ^ 2) - (C + 2 * (C ^ 3 / ε ^ 2)) ≤ pert H a h ε M := by
  have hrad (t : ℝ) : 0 < rad t M :=
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (pow_pos hr 2) (sq_nonneg _))
  unfold pert barrier
  linear_combination hd + absorb_endpoint hC hp (hrad a) +
    absorb_endpoint hC hp (hrad (-a)) + mul_nonneg hp.le hb

/-- A single endpoint term of the barrier gives the full bound beyond the segment. -/
private theorem beyond_bound {H : E → ℝ} {a h ε k D : ℝ} {M : E}
    (hp : 0 < ε) (hk : 0 < k) (hH : 0 < H M) (hb : 0 ≤ 1 + h ^ 2 - M.2 ^ 2)
    (hz : a < |M.2|) (hr : ‖M.1‖ ≤ D) (hu : |M.2| ≤ a + k * D)
    (hsmall : D ≤ ε / (1 + k) ^ 3) :
    1 ≤ D ^ 2 * pert H a h ε M := by
  obtain ⟨t, ht, hR, hRD⟩ := near_endpoint hz hr hu
  have hn (s : ℝ) : 0 ≤ 1 / rad s M ^ 3 :=
    div_nonneg zero_le_one (pow_nonneg (Real.sqrt_nonneg _) _)
  have hterm : 1 / rad t M ^ 3 ≤ barrier a h M := by
    unfold barrier
    rcases ht with rfl | rfl
    · exact (le_add_of_nonneg_left hb).trans (le_add_of_nonneg_right (hn _))
    · exact le_add_of_nonneg_left (add_nonneg hb (hn _))
  have hpert : ε / rad t M ^ 3 ≤ pert H a h ε M := by
    rw [← mul_one_div]
    exact (mul_le_mul_of_nonneg_left hterm hp.le).trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity) hH.le))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpert (sq_nonneg D))
  rw [← mul_div_assoc, one_le_div₀ (pow_pos hR _)]
  calc
    rad t M ^ 3 ≤ ((1 + k) * D) ^ 3 := pow_le_pow_left₀ hR.le hRD 3
    _ = D ^ 2 * (D * (1 + k) ^ 3) := by ring
    _ ≤ D ^ 2 * ε :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mp hsmall) (sq_nonneg D)

theorem small_cost {H : E → ℝ} {a h c ε k : ℝ} (p : Profile H a h c) (hp : 0 < ε) (hk : 1 ≤ k)
    (hd : ∀ P, reg a h c P → |P.2| ≤ a →
      1 / ‖P.1‖ ^ 2 - H P ≤ k * (1 + 1 / rad a P ^ 2 + 1 / rad (-a) P ^ 2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (M : E) (D : ℝ), reg a h c M → 0 < D → D ≤ δ →
       ‖M.1‖ ≤ D → |M.2| ≤ a + k * D → 1 ≤ D ^ 2 * pert H a h ε M := by
  have hk' : 0 < k := zero_lt_one.trans_le hk
  let C := (1 + ε) * k
  have hC : 0 < C := by unfold C; positivity
  let L := C + 2 * (C ^ 3 / ε ^ 2)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨min 1 (min (ε / L) (ε / (1 + k) ^ 3)), ?_, ?_⟩
  · exact lt_min zero_lt_one (lt_min (div_pos hp hL) (by positivity))
  intro M D hM hD hδ hr hu
  simp only [le_min_iff] at hδ
  have hb : 0 ≤ 1 + h ^ 2 - M.2 ^ 2 := by
    obtain ⟨hl, ht⟩ := abs_le.mp hM.1.1.le
    exact sub_nonneg.mpr ((sq_le_sq' hl ht).trans (le_add_of_nonneg_left zero_le_one))
  rcases le_or_gt |M.2| a with hz | hz
  · have hrpos : 0 < ‖M.1‖ := norm_pos_iff.mpr (fun he => hM.2 ⟨he, hz⟩)
    have hscaled : (1 + ε) * (1 / ‖M.1‖ ^ 2 - H M) ≤
        C * (1 + 1 / rad a M ^ 2 + 1 / rad (-a) M ^ 2) := by
      unfold C
      rw [mul_assoc (1 + ε) k]
      exact mul_le_mul_of_nonneg_left (hd M hM hz) (by positivity)
    have hpert : (1 + ε) * (1 / ‖M.1‖ ^ 2) - L ≤ pert H a h ε M :=
      middle_bound hp hC hrpos hb hscaled
    have hratio : 1 ≤ D ^ 2 * (1 / ‖M.1‖ ^ 2) := by
      rw [mul_one_div, one_le_div₀ (pow_pos hrpos _)]
      exact pow_le_pow_left₀ hrpos.le hr 2
    have hloss : D ^ 2 * L ≤ ε :=
      (mul_le_mul_of_nonneg_right (sq_le hD.le hδ.1) hL.le).trans
        ((le_div_iff₀ hL).mp hδ.2.1)
    linear_combination (1 + ε) * hratio + D ^ 2 * hpert + hloss
  · exact beyond_bound hp hk' (p.pos M hM) hb hz hr hu hδ.2.2

end Nobili
