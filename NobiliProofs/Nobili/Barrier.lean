module

public import NobiliProofs.Nobili.Defs
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

open Filter Topology
noncomputable section
namespace Nobili

theorem Trace.add {f g : E → ℝ} {P : E} {l m : ℝ} (hf : Trace f P l) (hg : Trace g P m) :
    Trace (fun X => f X + g X) P (l + m) := by
  obtain ⟨b, c, hj, hc⟩ := hf
  obtain ⟨d, e, hk, he⟩ := hg
  refine ⟨fun i => b i + d i, fun i => c i + e i, ?_, by rw [Finset.sum_add_distrib, hc, he]⟩
  intro i
  obtain ⟨u, hu, hu₀, du⟩ := hj i
  obtain ⟨v, hv, hv₀, dv⟩ := hk i
  refine ⟨fun t => u t + v t, ?_, by simp only [hu₀, hv₀], du.fun_add dv⟩
  filter_upwards [hu, hv] with t ht kt
  exact ht.fun_add kt

theorem Trace.scale {f : E → ℝ} {P : E} {l : ℝ} (hf : Trace f P l) (s : ℝ) :
    Trace (fun X => s * f X) P (s * l) := by
  obtain ⟨b, c, hj, hc⟩ := hf
  refine ⟨fun i => s * b i, fun i => s * c i, ?_, by rw [← Finset.mul_sum, hc]⟩
  intro i
  obtain ⟨u, hu, hu₀, du⟩ := hj i
  refine ⟨fun t => s * u t, ?_, by simp only [hu₀], du.const_mul s⟩
  filter_upwards [hu] with t ht
  exact ht.const_mul s

private def offset (a : ℝ) (P : E) : Axis → ℝ
  | none => P.2 - a
  | some i => P.1 i

private theorem radius_sq (a : ℝ) (P : E) :
    rad a P ^ 2 = ‖P.1‖ ^ 2 + (P.2 - a) ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem offset_sq_sum (a : ℝ) (P : E) :
    ∑ i, offset a P i ^ 2 = rad a P ^ 2 := by
  rw [Fintype.sum_option, radius_sq, EuclideanSpace.real_norm_sq_eq, add_comm]
  rfl

private theorem radius_line (a : ℝ) (P : E) (i : Axis) (t : ℝ) :
    rad a (line P i t) = Real.sqrt (rad a P ^ 2 + 2 * offset a P i * t + t ^ 2) := by
  rw [radius_sq, rad]
  congr 1
  cases i with
  | none =>
    simp [line, unit, offset]
    ring
  | some j =>
    simp [line, unit, offset, norm_add_sq_real, real_inner_smul_right,
      EuclideanSpace.inner_single_right, norm_smul]
    ring

private theorem radius_pos {a d : ℝ} {P : E} (hp : ¬ seg a P) (hd : |d| ≤ a) :
    0 < rad d P := by
  rw [rad, Real.sqrt_pos]
  by_cases hx : P.1 = 0
  · have hz : P.2 ≠ d := fun h => hp ⟨hx, h.symm ▸ hd⟩
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hz))
  · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr hx) _) (sq_nonneg _)

/-- The inverse cube on a line, with radius r and signed component z at time zero.
Positivity is needed only locally, since the line can pass through the pole. -/
private theorem kernel_jet {r : ℝ} (hr : 0 < r) (z : ℝ) :
    Jet (fun t => 1 / Real.sqrt (r ^ 2 + 2 * z * t + t ^ 2) ^ 3)
      (-3 * z / r ^ 5) (-3 / r ^ 5 + (15 / r ^ 7) * z ^ 2) := by
  let q : ℝ → ℝ := fun t => r ^ 2 + 2 * z * t + t ^ 2
  let R : ℝ → ℝ := fun t => Real.sqrt (q t)
  have hR : R 0 = r := by simp [R, q, Real.sqrt_sq hr.le]
  have h₀ : R 0 ≠ 0 := by rw [hR]; exact hr.ne'
  have dq (t : ℝ) : HasDerivAt q (2 * (z + t)) t := by
    have ht := hasDerivAt_id' t
    apply (((ht.const_mul (2 * z)).const_add (r ^ 2)).fun_add (ht.fun_pow 2)).congr_deriv
    ring
  have dR (t : ℝ) (ht : R t ≠ 0) : HasDerivAt R ((z + t) / R t) t := by
    have hn : q t ≠ 0 := fun he => ht (by simp [R, he])
    apply ((dq t).sqrt hn).congr_deriv
    exact mul_div_mul_left _ _ two_ne_zero
  refine ⟨fun t => -3 * (z + t) / R t ^ 5, ?_, by simp only [add_zero, hR], ?_⟩
  · filter_upwards [(dR 0 h₀).continuousAt.eventually_ne h₀] with t ht
    apply ((hasDerivAt_const t (1 : ℝ)).fun_div ((dR t ht).fun_pow 3)
      (pow_ne_zero 3 ht)).congr_deriv
    norm_num
    field_simp
  · have dn := ((hasDerivAt_id' (0 : ℝ)).const_add z).const_mul (-3 : ℝ)
    apply (dn.fun_div ((dR 0 h₀).fun_pow 5) (pow_ne_zero 5 h₀)).congr_deriv
    rw [hR]
    norm_num
    field_simp
    ring

private theorem trace_kernel {a : ℝ} {P : E} (hr : 0 < rad a P) :
    Trace (fun Q => 1 / rad a Q ^ 3) P 0 := by
  refine ⟨fun i => -3 * offset a P i / rad a P ^ 5,
    fun i => -3 / rad a P ^ 5 + (15 / rad a P ^ 7) * offset a P i ^ 2, ?_, ?_⟩
  · intro i
    simp_rw [radius_line]
    exact kernel_jet hr (offset a P i)
  · have card : Fintype.card Axis = 5 := by simp [Axis]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card,
      nsmul_eq_mul, ← Finset.mul_sum, offset_sq_sum]
    norm_num
    field_simp
    ring

private theorem trace_quadratic (h : ℝ) (P : E) :
    Trace (fun Q => 1 + h ^ 2 - Q.2 ^ 2) P (-2) := by
  refine ⟨fun i => if i = none then -2 * P.2 else 0,
    fun i => if i = none then -2 else 0, ?_, by rw [Fintype.sum_option]; simp⟩
  intro i
  cases i with
  | none =>
    simp [line, unit]
    refine ⟨fun t => -2 * (P.2 + t), Eventually.of_forall ?_, by simp, ?_⟩
    · intro t
      apply ((((hasDerivAt_id' t).const_add P.2).fun_pow 2).const_sub
        (1 + h ^ 2)).congr_deriv
      ring
    · simpa only [mul_one] using
        ((hasDerivAt_id' (0 : ℝ)).const_add P.2).const_mul (-2 : ℝ)
  | some j =>
    simp [line, unit]
    exact ⟨fun _ => 0, Eventually.of_forall (fun t => hasDerivAt_const t _), rfl,
      hasDerivAt_const _ _⟩

theorem trace_barrier {a h : ℝ} {P : E} (ha : 0 < a) (hp : ¬ seg a P) :
    Trace (barrier a h) P (-2) := by
  have hpos : 0 < rad a P := radius_pos hp (abs_of_pos ha).le
  have hneg : 0 < rad (-a) P := radius_pos hp (by rw [abs_neg, abs_of_pos ha])
  simpa only [add_zero] using!
    (((trace_quadratic h P).add (trace_kernel hpos)).add (trace_kernel hneg))

end Nobili
