module

public import NobiliProofs.Vessel.Decay

@[expose] public section

/-!
# Real reconstruction with nonnegative frequencies

The coefficients remain indexed by all integers. Conjugating the
negative modes lets both signs use a single positive radial parameter.
-/

open Filter Topology Set MeasureTheory
open scoped Real ContDiff ComplexConjugate
noncomputable section
namespace Nobili.Vessel

def phase (k y : ℝ) : ℂ := Complex.exp (((k*y : ℝ) : ℂ)*Complex.I)
def mode (b : ℂ) (k y : ℝ) : ℝ := (b*phase k y).re
def fold (b : ℤ → ℂ) (n : ℤ) := if n < 0 then conj (b n) else b n

variable {T : ℝ} {f : ℝ → ℂ} {b : ℤ → ℂ}

theorem phase_norm (k y : ℝ) : ‖phase k y‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem mode_bound (b : ℂ) (k y : ℝ) : |mode b k y| ≤ ‖b‖ := by
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,phase_norm,mul_one])

theorem mode_periodic (hT : 0 < T) (b : ℂ) (n : ℤ) :
    Function.Periodic (mode b (freq T n)) T := by
  intro y
  have he : ((freq T n * (y + T) : ℝ) : ℂ)*Complex.I =
      ((freq T n * y : ℝ) : ℂ) * Complex.I +
        ((|n|:ℤ):ℂ)*(2*(π:ℂ)*Complex.I) := by
    have hx : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    have hw : |(n:ℝ)| = ((|n|:ℤ):ℝ) := by norm_cast
    unfold freq
    push_cast
    rw [hw,Complex.ofReal_intCast]
    field_simp
  unfold mode phase
  rw [he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem folded_rapid (h : Rapid T b) : Rapid T (fold b) := by
  intro j
  refine (h j).congr fun n => ?_
  by_cases hn : n < 0 <;> simp [fold,hn]

theorem folded_term (b : ℤ → ℂ) (n : ℤ) (T x : ℝ) :
    (b n • AddCircle.fourier n (x : AddCircle T)).re = mode (fold b n) (freq T n) x := by
  rw [smul_eq_mul,AddCircle.fourier_coe_apply]
  unfold freq mode fold phase
  by_cases hn : n < 0
  · have hn' : (n:ℝ) < 0 := by exact_mod_cast hn
    rw [ite_eq_left hn,abs_of_neg hn']
    have he : (((2*π* -(n:ℝ)/T*x : ℝ) : ℂ)*Complex.I) =
        conj (2*(π:ℂ)*Complex.I*(n:ℂ)*x/T) := by
      push_cast
      simp only [map_div₀,map_mul,Complex.conj_ofReal,Complex.conj_I,map_ofNat,map_intCast]
      ring
    rw [he,Complex.exp_conj,← map_mul,Complex.conj_re]
  · have hn' : (0:ℝ) ≤ n := by exact_mod_cast le_of_not_gt hn
    rw [ite_eq_right hn,abs_of_nonneg hn']
    have he : (((2*π*(n:ℝ)/T*x : ℝ) : ℂ)*Complex.I) =
        2*(π:ℂ)*Complex.I*(n:ℂ)*x/T := by push_cast; ring
    rw [he]

theorem reconstruction (hT : 0 < T) (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f T)
    (x : ℝ) : HasSum (fun n => mode (fold (coeff hT f) n) (freq T n) x) (f x).re := by
  let _ : Fact (0 < T) := ⟨hT⟩
  let F : C(AddCircle T,ℂ) := ⟨hp.lift,continuous_coinduced_dom.mpr hf.continuous⟩
  have hF (u : ℝ) : F (u : AddCircle T) = f u := hp.lift_coe u
  have he : AddCircle.fourierCoeff F = coeff hT f := by
    funext n
    rw [coeff,AddCircle.fourierCoeffOn_eq_integral,AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0]
    simp only [zero_add,hF]
    exact congrArg (fun d : ℝ => (1/d) •
      ∫ t in (0:ℝ)..T, @AddCircle.fourier d (-n) (t : AddCircle d) • f t) (sub_zero T).symm
  have hs : Summable (AddCircle.fourierCoeff F) := by
    rw [he]
    exact summable_norm_iff.mp (by simpa only [pow_zero,one_mul] using coeff_rapid hT hf hp 0)
  have ht := AddCircle.hasSum_fourier_series_apply_of_summable hs (x : AddCircle T)
  rw [hF,he] at ht
  exact (Complex.reCLM.hasSum ht).congr_fun (fun n => (folded_term (coeff hT f) n T x).symm)

theorem fourier_data (hT : 0 < T) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hp : Function.Periodic g T) :
    ∃ d : ℤ → ℂ, Rapid T d ∧ ∀ y, HasSum (fun n => mode (d n) (freq T n) y) (g y) := by
  let F := fun y => (g y : ℂ)
  have hf : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hg
  have hq : Function.Periodic F T := fun y => congrArg Complex.ofReal (hp y)
  exact ⟨fold (coeff hT F),folded_rapid (coeff_rapid hT hf hq),reconstruction hT hf hq⟩

end Nobili.Vessel
