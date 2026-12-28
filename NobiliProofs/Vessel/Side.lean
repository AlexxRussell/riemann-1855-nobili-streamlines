module

public import NobiliProofs.Vessel.Dual
public import NobiliProofs.Vessel.Bound
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Prescribing the side flux

The constant Fourier coefficient disappears on differentiating.
All other coefficients are restored exactly by the circular average.
-/

open Real Filter Topology Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace Nobili.Vessel

variable {c T : ℝ} {b : ℤ → ℂ}

theorem one_term (hc : 0 < c) (hT : 0 < T) (b : ℤ → ℂ) (z : ℝ) (n : ℤ) :
    (∫ t in (0:ℝ)..2*π, cos t * term c T cap (grow T b) n (c*cos t,z)) =
      mult c (freq T n) * mode (b n) (freq T n) z := by
  rw [mult,← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro t _
  have hx : c * cos t ≤ c := by simpa using mul_le_mul_of_nonneg_left (cos_le_one t) hc.le
  have he : freq T n * (c*cos t-c) < 1 :=
    lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (omega_nonneg hT n)
      (sub_nonpos.mpr hx)) zero_lt_one
  simp only [term,cap_ok.left _ he,grow,mode_grow]
  ring

theorem radial_sum (hc : 0 < c) (hT : 0 < T) (hb : Rapid T b) (z : ℝ) :
    HasSum (fun n => mult c (freq T n) * mode (b n) (freq T n) z)
      (∫ t in (0:ℝ)..2*π, cos t * dr (wave c T cap b) (c*cos t,z)) := by
  rw [wave_x c hT cap_ok hb]
  have h : (fun t : ℝ => cos t * wave c T (deriv cap) (grow T b) (c*cos t,z)) =
      fun t : ℝ => cos t * wave c T cap (grow T b) (c*cos t,z) := by
    funext t
    have hx : c * cos t ≤ c := by simpa using mul_le_mul_of_nonneg_left (cos_le_one t) hc.le
    rw [wave_match hT cap_ok.step _ (p := (c*cos t,z)) hx]
  rw [h]
  obtain ⟨u,hu,hu'⟩ := term_bound c cap_ok (hb.grow hT)
  let F := fun n (t : ℝ) => cos t * term c T cap (grow T b) n (c*cos t,z)
  have hF (n : ℤ) : Continuous (F n) := by
    have hcap := cap_ok.smooth.continuous
    unfold F term
    dsimp only
    fun_prop
  have hf : HasSum (fun n => ∫ t in (0:ℝ)..2*π, F n t)
      (∫ t in (0:ℝ)..2*π, cos t * wave c T cap (grow T b) (c*cos t,z)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (F := F)
      (fun n _ => u n) (fun n => (hF n).aestronglyMeasurable) ?_
      (Eventually.of_forall (fun _ _ => hu)) intervalIntegrable_const ?_
    · intro n
      refine Eventually.of_forall fun t _ => ?_
      unfold F
      rw [norm_mul]
      apply le_trans _ (hu' n (c*cos t,z))
      exact mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact abs_cos_le_one t)
    · exact Eventually.of_forall fun t _ => (sums c cap_ok (hb.grow hT) (c*cos t,z)).mul_left (cos t)
  exact hf.congr_fun (fun n => (one_term hc hT b z n).symm)

theorem restore (hc : 0 < c) (hT : 0 < T) (b : ℤ → ℂ) (z : ℝ) (n : ℤ) :
    mult c (freq T n) * mode (divide c T b n) (freq T n) z =
      mode (b n) (freq T n) z - (if n = 0 then (b 0).re else 0) := by
  by_cases hn : n = 0
  · subst n
    simp [freq,mult,mode,phase]
  · have e : (mult c (freq T n) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mult_pos hc hT hn).ne'
    rw [ite_eq_right hn,sub_zero,mode,mode,← Complex.re_ofReal_mul,← mul_assoc,
      divide,mul_div_cancel₀ _ e]

theorem solve_planar (hc : 0 < c) (hT : 0 < T) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hp : Function.Periodic g T) :
    ∃ (G H : M → ℝ) (B : ℝ), Planar c T G H ∧
      ∀ z, (∫ t in (0:ℝ)..2*π, cos t * dr G (c*cos t,z)) = g z - B := by
  obtain ⟨b,hb,he⟩ := fourier_data hT hg hp
  have hd := divide_rapid hc hT hb
  refine ⟨_,_,(b 0).re,wave_planar c hT hd,fun z => ?_⟩
  exact (radial_sum hc hT hd z).unique
    (((he z).sub (hasSum_ite_eq (0:ℤ) (b 0).re)).congr_fun (restore hc hT b z))

end Nobili.Vessel
