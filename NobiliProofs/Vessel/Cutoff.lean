module

public import NobiliProofs.Vessel.Fourier
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-!
# Extending the modes smoothly past the side

Only the negative half of the exponential is used on the vessel. A
smooth truncation on the other half gives a global bound, including
for each successively differentiated family.
-/

open Filter Topology Set
open scoped Real ContDiff
noncomputable section
namespace Nobili.Vessel

structure Cutoff (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  left : ∀ t, t < 1 → f t = Real.exp t
  right : ∀ t, 2 < t → f t = 0

def cap (t : ℝ) := Real.exp t * Real.smoothTransition (2-t)

theorem cap_ok : Cutoff cap := by
  refine ⟨Real.contDiff_exp.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)),?_,?_⟩
  · intro t ht
    rw [cap,Real.smoothTransition.one_of_one_le (by linarith),mul_one]
  · intro t ht
    rw [cap,Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero]

variable {f : ℝ → ℝ} {T : ℝ} {b : ℤ → ℂ}

theorem Cutoff.step (hf : Cutoff f) : Cutoff (deriv f) := by
  refine ⟨(contDiff_infty_iff_deriv.mp hf.smooth).2,?_,?_⟩
  · intro t ht
    refine ((Real.hasDerivAt_exp t).congr_of_eventuallyEq ?_).deriv
    filter_upwards [gt_mem_nhds ht] with y hy using hf.left y hy
  · intro t ht
    refine ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [lt_mem_nhds ht] with y hy using hf.right y hy

theorem Cutoff.bound (hf : Cutoff f) : ∃ B : ℝ, 0 < B ∧ ∀ x, |f x| ≤ B := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.smooth.continuous.continuousOn : ContinuousOn f (Icc 0 2))
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right ..),fun t => ?_⟩
  by_cases ht : t < 0
  · rw [hf.left t (by linarith),abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_one_iff.mpr ht.le).trans (le_max_right ..)
  by_cases hu : 2 < t
  · rw [hf.right t hu,abs_zero]
    exact zero_le_one.trans (le_max_right ..)
  rw [← Real.norm_eq_abs]
  exact (hC t ⟨le_of_not_gt ht,le_of_not_gt hu⟩).trans (le_max_left ..)

def grow (T : ℝ) (b : ℤ → ℂ) (n : ℤ) := (freq T n:ℂ)*b n
def turn (b : ℤ → ℂ) (n : ℤ) := Complex.I*b n
def spin (T : ℝ) (b : ℤ → ℂ) := grow T (turn b)

theorem Rapid.norm (h : Rapid T b) : Summable (fun n => ‖b n‖) := by
  simpa only [pow_zero,one_mul] using h 0

theorem Rapid.grow (h : Rapid T b) (hT : 0 < T) : Rapid T (Vessel.grow T b) := by
  intro j
  refine (h (j+1)).congr fun n => ?_
  rw [Vessel.grow,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (omega_nonneg hT n),pow_succ,mul_assoc]

theorem Rapid.turn (h : Rapid T b) : Rapid T (Vessel.turn b) := by
  intro j
  refine (h j).congr fun n => ?_
  rw [Vessel.turn,norm_mul,Complex.norm_I,one_mul]

theorem Rapid.spin (h : Rapid T b) (hT : 0 < T) : Rapid T (Vessel.spin T b) :=
  h.turn.grow hT

theorem mode_deriv (u : ℂ) (k y : ℝ) :
    HasDerivAt (mode u k) (mode (k * (Complex.I*u)) k y) y := by
  have hl : HasDerivAt (fun z : ℝ => ((k*z:ℝ):ℂ)*Complex.I) ((k:ℂ)*Complex.I) y :=
    (hasDerivAt_const_mul (x := y) k).ofReal_comp.mul_const Complex.I
  have he := (hl.cexp.const_mul u)
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y he).congr_deriv ?_
  change (u * (phase k y * ((k:ℂ)*Complex.I))).re =
    (((k:ℂ)*(Complex.I*u))*phase k y).re
  congr 1
  ring

theorem mode_grow (u : ℂ) (k y : ℝ) :
    mode ((k:ℂ) * u) k y = k * mode u k y := by
  rw [mode,mul_assoc,Complex.re_ofReal_mul,mode]

end Nobili.Vessel
