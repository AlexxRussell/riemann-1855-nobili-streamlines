module

public import NobiliProofs.Vessel.Decay
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# The multiplier for cancelling a radial flux

An integration by parts makes the multiplier positive. We use a short
subinterval adjacent to zero to pay at most one power of frequency
for its reciprocal.
-/

open Real Filter Topology Set MeasureTheory
noncomputable section
namespace Nobili.Vessel

def mult (c k : ℝ) := ∫ t in (0:ℝ)..2*π, k * (cos t * exp (k*(c*cos t-c)))

theorem mult_identity (c k : ℝ) :
    mult c k = k^2*c * ∫ t in (0:ℝ)..2*π, sin t ^ 2 * exp (k*(c*cos t-c)) := by
  let f (t : ℝ) := cos t * exp (k*(c*cos t-c))
  let g (t : ℝ) := sin t ^ 2 * exp (k*(c*cos t-c))
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hd (t : ℝ) : HasDerivAt (fun x => sin x * exp (k*(c*cos x-c)))
      (f t - k*c*g t) t := by
    have hx := ((((hasDerivAt_cos t).const_mul c).sub_const c).const_mul k).exp
    refine ((hasDerivAt_sin t).mul hx).congr_deriv ?_
    unfold f g
    ring
  have hm : Continuous (fun t => k*c*g t) := continuous_const.mul hg
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 2*π)
    (f' := fun t => f t - k*c*g t) (fun t _ => hd t)
    ((hf.sub hm).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (hm.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,sin_two_pi,sin_zero,zero_mul,zero_mul,sub_zero] at hi
  change (∫ t in (0:ℝ)..2*π, k*f t) = k^2*c * ∫ t in (0:ℝ)..2*π, g t
  rw [intervalIntegral.integral_const_mul,sub_eq_zero.mp hi]
  ring

variable {c k ρ t T : ℝ}

theorem multiplier_local (hc : 0 < c) (hk : 0 < k) (hρ : 0 < ρ)
    (ht : t ∈ Icc (ρ/(2*k)) (ρ/k)) (ht₁ : t ≤ 1) :
    (ρ/(4*k))^2 * exp (-(ρ*c)) ≤ sin t ^ 2 * exp (k*(c*cos t-c)) := by
  have ht₀ : 0 ≤ t := (by positivity : 0 ≤ ρ/(2*k)).trans ht.1
  have hh : ρ/(4*k) ≤ sin t := by
    have hs : ρ/(4*k) ≤ t/2 := by
      have he := (div_le_iff₀ (by positivity : 0 < 2*k)).mp ht.1
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hp : t^3 ≤ t*1^2 := by rw [show t^3=t*t^2 by ring]; gcongr
    exact hs.trans ((by nlinarith : t/2 ≤ t-t^3/6).trans (Real.sin_ge_sub_cube ht₀))
  have he : -(ρ*c) ≤ k*(c*cos t-c) := by
    have h₁ : -t ≤ cos t - 1 := by
      have hh := abs_cos_sub_cos_le t 0
      rw [cos_zero,sub_zero,abs_of_nonneg ht₀] at hh
      exact (abs_le.mp hh).1
    have h₂ := (le_div_iff₀ hk).mp ht.2
    linarith only [mul_le_mul_of_nonneg_left h₁ (mul_pos hc hk).le,
      mul_le_mul_of_nonneg_left h₂ hc.le]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hh 2) (exp_le_exp.mpr he)
    (exp_pos _).le (sq_nonneg _)

theorem mult_lower (hc : 0 < c) (hρ : 0 < ρ) (hk : ρ ≤ k) :
    c*ρ^3 * exp (-(ρ*c))/32 ≤ k*mult c k := by
  have hk' := hρ.trans_le hk
  let u := ρ/(2*k)
  let v := ρ/k
  let L := (ρ/(4*k))^2 * exp (-(ρ*c))
  let g (t : ℝ) := sin t ^ 2 * exp (k*(c*cos t-c))
  have hg : Continuous g := by unfold g; fun_prop
  have hu : (0:ℝ) ≤ u := by unfold u; positivity
  have hv : v ≤ 1 := (div_le_one hk').mpr hk
  have huv : u ≤ v := by unfold u v; gcongr; linarith
  have h₂ : (∫ _t in u..v, L) ≤ ∫ t in u..v, g t := by
    exact intervalIntegral.integral_mono_on huv intervalIntegrable_const
      (hg.intervalIntegrable _ _) (fun _ ht => multiplier_local hc hk' hρ ht (ht.2.trans hv))
  have h₃ : (∫ t in u..v, g t) ≤ ∫ t in (0:ℝ)..2*π, g t := by
    refine intervalIntegral.integral_mono_interval hu huv (hv.trans (by linarith [Real.two_le_pi]))
      (Eventually.of_forall fun t => ?_) (hg.intervalIntegrable _ _)
    change 0 ≤ sin t ^ 2 * exp (k*(c*cos t-c))
    positivity
  have hb := h₂.trans h₃
  rw [intervalIntegral.integral_const,smul_eq_mul] at hb
  rw [mult_identity]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ k^2*c)) hk'.le)
  unfold L u v
  field_simp
  ring

def bottom (T : ℝ) := min 1 (2*π/T)
def base (c T : ℝ) := c*(bottom T)^3 * exp (-(bottom T*c))/32

theorem bottom_pos (hT : 0 < T) : 0 < bottom T := by unfold bottom; positivity
theorem base_pos (hc : 0 < c) (hT : 0 < T) : 0 < base c T := by
  unfold base
  have hp := bottom_pos hT
  positivity

theorem mult_freq (hc : 0 < c) (hT : 0 < T) {n : ℤ} (hn : n ≠ 0) :
    base c T ≤ freq T n * mult c (freq T n) := by
  apply mult_lower hc (bottom_pos hT) ((min_le_right ..).trans (omega_lower hT hn))

theorem mult_pos (hc : 0 < c) (hT : 0 < T) {n : ℤ} (hn : n ≠ 0) :
    0 < mult c (freq T n) :=
  pos_of_mul_pos_right ((base_pos hc hT).trans_le (mult_freq hc hT hn)) (omega_pos hT hn).le

def divide (c T : ℝ) (b : ℤ → ℂ) (n : ℤ) := b n / (mult c (freq T n) : ℂ)

theorem divide_rapid (hc : 0 < c) (hT : 0 < T) {b : ℤ → ℂ} (h : Rapid T b) :
    Rapid T (divide c T b) := by
  intro j
  refine Summable.of_norm_bounded_eventually ((h (j+1)).div_const (base c T)) ?_
  filter_upwards [eventually_cofinite_ne 0] with n hn
  have hb := base_pos hc hT
  have hm := mult_pos hc hT hn
  have hk := omega_pos hT hn
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),divide,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hm,← mul_div_assoc]
  rw [div_le_div_iff₀ hm hb,pow_succ]
  linarith only [mul_le_mul_of_nonneg_left (mult_freq hc hT hn)
    (by positivity : 0 ≤ freq T n ^ j * ‖b n‖)]

end Nobili.Vessel
