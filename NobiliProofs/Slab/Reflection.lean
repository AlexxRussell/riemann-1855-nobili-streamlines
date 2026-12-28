module

public import NobiliProofs.Slab.Delta

@[expose] public section

/-! Reindexing whole pairs gives both reflections, including when the poles coalesce. -/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili.Images

def mirror : Equiv.Perm ℤ where
  toFun n := 1-n
  invFun n := 1-n
  left_inv n := by ring
  right_inv n := by ring

theorem parity (n : ℤ) : (-1:ℝ)^(-n) = (-1:ℝ)^n := by
  rw [← inv_zpow',inv_neg,inv_one]

theorem mirror_sign (n : ℤ) : (-1:ℝ)^(1-n) = -((-1:ℝ)^n) := by
  rw [sub_eq_add_neg,zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0),parity,zpow_one,neg_one_mul]

theorem charge_odd (a h r z : ℝ) (n : ℤ) :
    charge a h (-n) (r^2,-z) = charge (-a) h n (r^2,z) := by
  have e : -z-loc a h (-n) = -(z-loc (-a) h n) := by
    unfold loc
    rw [Int.cast_neg]
    ring
  simp only [charge,gap,e,neg_sq]

theorem charge_even (a h r z : ℝ) (n : ℤ) :
    charge a h (1-n) (r^2,2*h-z) = charge (-a) h n (r^2,z) := by
  have e : 2*h-z-loc a h (1-n) = -(z-loc (-a) h n) := by
    unfold loc
    rw [Int.cast_sub,Int.cast_one]
    ring
  simp only [charge,gap,e,neg_sq]

theorem solution_odd (a h r z : ℝ) :
    solution a h (r,-z) = -solution a h (r,z) := by
  unfold solution
  rw [← (Equiv.neg ℤ).tsum_eq (fun n => pair a h n (r,-z)),← tsum_neg]
  refine tsum_congr fun n => ?_
  change pair a h (-n) (r,-z) = -pair a h n (r,z)
  simp only [pair,Function.comp_apply,square,joined,parity,charge_odd,neg_neg]
  ring

theorem solution_even (a h r z : ℝ) :
    solution a h (r,2*h-z) = solution a h (r,z) := by
  unfold solution
  rw [← mirror.tsum_eq (fun n => pair a h n (r,2*h-z))]
  refine tsum_congr fun n => ?_
  change pair a h (1-n) (r,2*h-z) = pair a h n (r,z)
  simp only [pair,Function.comp_apply,square,joined,mirror_sign,charge_even,neg_neg]
  ring

theorem insulated (a : ℝ) {h r : ℝ} (hh : 0 < h) (hr : 0 < r) :
    dz (solution a h) (r,h) = 0 := by
  have hd := vertical (solution_smooth a hh (p := (r,h)) hr)
  have he := hd.comp_of_eq h ((hasDerivAt_id' h).const_sub (2*h)) (by ring)
  have hc : HasDerivAt (fun y => solution a h (r,y)) (dz (solution a h) (r,h) * -1) h :=
    he.congr_of_eventuallyEq (Eventually.of_forall fun x => (solution_even a h r x).symm)
  linarith [hd.unique hc]

end Nobili.Images
