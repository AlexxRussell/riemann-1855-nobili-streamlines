module

public import NobiliProofs.Slab.Charges

@[expose] public section

/-! Remove the actual image poles before differentiating on the axis. -/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili.Images

def regularPart (a h : ℝ) (n : ℤ) (p : M) : ℝ :=
  (-1 : ℝ)^n * ((if n = 0 then 0 else charge a h n p)
    - (if n = 1 ∧ a = h then 0 else charge (-a) h n p))

def remainder (a h : ℝ) (p : M) := ∑' n, regularPart a h n p

variable {a h t r z : ℝ} {n : ℤ} {p : M}

theorem right_pole (ha : 0 < a) (hah : a ≤ h) (hz : z ∈ Icc 0 h) (hn : n ≠ 0) :
    z ≠ loc a h n := by
  have hh := ha.trans_le hah
  unfold loc
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have hn' : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    have hl := mul_le_mul_of_nonneg_right hn' hh.le
    linarith [hz.1]
  · have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hl := mul_le_mul_of_nonneg_right hn' hh.le
    linarith [hz.2]

theorem left_pole (ha : 0 < a) (hah : a ≤ h) (hz : z ∈ Icc 0 h)
    (hn : ¬ (n=1 ∧ a=h)) : z ≠ loc (-a) h n := by
  have hh := ha.trans_le hah
  unfold loc
  rcases lt_trichotomy n 1 with hneg | he | hpos
  · have hn' : (n:ℝ) ≤ 0 := by exact_mod_cast (show n ≤ 0 by omega)
    have hl := mul_le_mul_of_nonneg_right hn' hh.le
    linarith [hz.1]
  · subst n
    have hs : a < h := lt_of_le_of_ne hah fun h => hn ⟨rfl,h⟩
    rw [Int.cast_one]
    linarith [hz.2]
  · have hn' : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hl := mul_le_mul_of_nonneg_right hn' hh.le
    linarith [hz.2]

theorem remainder_profile (ha : 0 < a) (hah : a ≤ h) (ht : 0 ≤ t) (hz : z ∈ Icc 0 h) :
    Profile (regularPart a h) (t,z) := by
  refine joined_profile a (ha.trans_le hah) id contDiffAt_id _ ?_ ?_
  · filter_upwards [eventually_cofinite_ne 0,eventually_cofinite_ne 1] with n h0 h1
    funext x
    simp [regularPart,joined,h0,h1]
  intro n
  have h₁ : ContDiffAt ℝ ∞ (fun q => if n = 0 then 0 else charge a h n q) (t,z) := by
    by_cases hn : n = 0
    · simp only [ite_eq_left hn]
      exact contDiffAt_const
    simp only [ite_eq_right hn]
    exact charge_smooth (add_pos_of_nonneg_of_pos ht
      (sq_pos_of_ne_zero (sub_ne_zero.mpr (right_pole ha hah hz hn))))
  have h₂ : ContDiffAt ℝ ∞ (fun q => if n = 1 ∧ a = h then 0 else charge (-a) h n q) (t,z) := by
    by_cases hn : n = 1 ∧ a = h
    · simp only [ite_eq_left hn]
      exact contDiffAt_const
    simp only [ite_eq_right hn]
    exact charge_smooth (add_pos_of_nonneg_of_pos ht
      (sq_pos_of_ne_zero (sub_ne_zero.mpr (left_pole ha hah hz hn))))
  exact contDiffAt_const.mul (h₁.sub h₂)

theorem removed (a h : ℝ) (n : ℤ) (p : M) :
    joined a h n p = regularPart a h n p +
      ((if n = 0 then charge a h 0 p else 0) +
       (if n = 1 then (if a = h then charge a h 0 p else 0) else 0)) := by
  by_cases h0 : n = 0
  · subst n
    simp [joined,regularPart]
    ring
  by_cases h1 : n = 1
  · subst n
    by_cases he : a = h
    · subst a
      have hid : loc (-h) h 1 = loc h h 0 := by simp [loc]; ring
      have hc : charge (-h) h 1 p = charge h h 0 p := by simp only [charge,gap,hid]
      simp only [joined, regularPart, zpow_one,ite_eq_left, hc,one_ne_zero, ite_false, and_self]
      ring
    simp [joined,regularPart,he]
  simp [joined,regularPart,h0,h1]

theorem source (ha : 0 < a) (hah : a ≤ h) (r : ℝ) (hz : z ∈ Icc 0 h) :
    solution a h (r,z) =
      (if a = h then 2 else 1) / Real.sqrt (r^2+(z-a)^2) + remainder a h (r^2,z) := by
  let p := (r^2,z)
  let X := charge a h 0 p
  let Y := if a = h then X else 0
  have hs : HasSum (fun n => pair a h n (r,z)) (remainder a h p + (X+Y)) := by
    have hr := (remainder_profile ha hah (sq_nonneg r) hz).converges.hasSum
    exact (hr.add ((hasSum_ite_eq (0:ℤ) X).add (hasSum_ite_eq (1:ℤ) Y))).congr_fun
      (fun n => removed a h n p)
  rw [solution, hs.tsum_eq]
  have hx : X = 1 / Real.sqrt (r^2+(z-a)^2) := by simp [X,p,charge,gap,loc]
  change remainder a h p + (X+Y) = _ + remainder a h p
  unfold Y
  rw [hx]
  split_ifs <;> ring

end Nobili.Images
