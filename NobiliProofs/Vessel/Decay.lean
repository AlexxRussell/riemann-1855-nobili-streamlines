module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.PSeries

@[expose] public section

/-!
# Smooth periodic wall data

A scalar Fourier coefficient loses one frequency factor under
antidifferentiation. We need rapid decay, but no analytic estimates
for the wall data.
-/

open Filter Topology Set MeasureTheory
open scoped Real ContDiff ComplexConjugate
noncomputable section
namespace Nobili.Vessel

def freq (T : ℝ) (n : ℤ) : ℝ := 2*π*|(n:ℝ)|/T
def coeff {T : ℝ} (hT : 0 < T) (f : ℝ → ℂ) (n : ℤ) := AddCircle.fourierCoeffOn hT f n
def Rapid (T : ℝ) (b : ℤ → ℂ) := ∀ m : ℕ, Summable (fun n => freq T n ^ m * ‖b n‖)

variable {T : ℝ} {f : ℝ → ℂ}

theorem omega_nonneg (hT : 0 < T) (n : ℤ) : 0 ≤ freq T n := by unfold freq; positivity

theorem omega_pos (hT : 0 < T) {n : ℤ} (hn : n ≠ 0) : 0 < freq T n := by
  unfold freq
  positivity

theorem omega_lower (hT : 0 < T) {n : ℤ} (hn : n ≠ 0) : 2*π/T ≤ freq T n := by
  have h₁ : 1 ≤ |(n:ℝ)| := by
    have hw : 1 ≤ |n| := by
      rcases le_total 0 n with he | he
      · rw [abs_of_nonneg he]; omega
      · rw [abs_of_nonpos he]; omega
    exact_mod_cast hw
  unfold freq
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) h₁) hT.le

theorem periodic_derivative (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  have hd (x : ℝ) := (hf.differentiable (by simp) x).hasDerivAt
  intro x
  have h := (hd (x+T)).scomp x ((hasDerivAt_id' x).add_const T)
  rw [one_smul] at h
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun y => (hp y).symm)).unique (hd x)

theorem coeff_bound (hT : 0 < T) (hf : Continuous f) :
    ∃ B : ℝ, ∀ n, ‖coeff hT f n‖ ≤ B := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn : ContinuousOn f (Icc 0 T))
  refine ⟨B,fun n => ?_⟩
  rw [coeff,AddCircle.fourierCoeffOn_eq_integral,norm_smul,Real.norm_eq_abs,sub_zero,
    abs_of_pos (one_div_pos.mpr hT)]
  have hi : ‖∫ x in (0:ℝ)..T, AddCircle.fourier (-n) (x : AddCircle T) • f x‖ ≤ B * |T-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have he : ‖AddCircle.fourier (-n) (x : AddCircle T)‖ = 1 := Circle.norm_coe _
    rw [norm_smul,he,one_mul]
    exact hB x (by simpa only [uIcc_of_le hT.le] using uIoc_subset_uIcc hx)
  rw [sub_zero,abs_of_pos hT] at hi
  exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 1/T)).trans_eq (by field_simp)

theorem coeff_step (hT : 0 < T) (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f T)
    {n : ℤ} (hn : n ≠ 0) :
    freq T n * ‖coeff hT f n‖ = ‖coeff hT (deriv f) n‖ := by
  have hd := contDiff_infty_iff_deriv.mp hf
  have ht : f T = f 0 := by simpa using hp 0
  have eq := AddCircle.fourierCoeffOn_of_hasDerivAt hT hn
    (fun x _ => (hd.1 x).hasDerivAt) (hd.2.continuous.intervalIntegrable _ _)
  have hq : 0 < |(n:ℝ)| := by positivity
  rw [ht,sub_self,mul_zero,zero_sub,Complex.ofReal_zero,sub_zero] at eq
  unfold coeff freq
  rw [eq]
  simp only [norm_mul,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_intCast,Complex.norm_I,norm_one,Complex.norm_ofNat,mul_one,
    abs_of_pos hT,abs_of_pos Real.pi_pos]
  field_simp

theorem coeff_power (hT : 0 < T) (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f T)
    (j : ℕ) : ∃ B : ℝ, ∀ n : ℤ, n ≠ 0 → freq T n ^ j * ‖coeff hT f n‖ ≤ B := by
  induction j generalizing f with
  | zero =>
    obtain ⟨B,hB⟩ := coeff_bound hT hf.continuous
    exact ⟨B,fun n _ => by simpa using hB n⟩
  | succ j ih =>
    obtain ⟨B,hB⟩ := ih (contDiff_infty_iff_deriv.mp hf).2 (periodic_derivative hf hp)
    refine ⟨B,fun n hn => ?_⟩
    rw [pow_succ,mul_assoc,coeff_step hT hf hp hn]
    exact hB n hn

theorem coeff_rapid (hT : 0 < T) (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f T) :
    Rapid T (coeff hT f) := by
  intro j
  obtain ⟨B,hB⟩ := coeff_power hT hf hp (j+2)
  have h₁ : Summable (fun n : ℤ => 1 / (n:ℝ)^2) := Real.summable_one_div_int_pow.mpr (by decide)
  refine Summable.of_norm_bounded_eventually (h₁.mul_left (B*(T/(2*π))^2)) ?_
  filter_upwards [eventually_cofinite_ne 0] with n hn
  have hω := omega_pos hT hn
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg hω.le _) (norm_nonneg _))]
  have he : freq T n ^ j * ‖coeff hT f n‖ ≤ B/(freq T n)^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hω)]
    have hbn := hB n hn
    rw [pow_add] at hbn
    linarith only [hbn]
  refine he.trans_eq ?_
  rw [freq,div_pow,mul_pow,sq_abs]
  simp only [mul_pow,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

end Nobili.Vessel
