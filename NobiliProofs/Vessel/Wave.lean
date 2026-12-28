module

public import NobiliProofs.Vessel.Cutoff
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Smoothness of the Fourier extension

Both partial derivatives have the same form with a new cutoff or a
new amplitude. Rapid summability lets us iterate the argument.
-/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili.Vessel

abbrev P := ℝ × ℝ
abbrev vx := ContinuousLinearMap.fst ℝ ℝ ℝ
abbrev vy := ContinuousLinearMap.snd ℝ ℝ ℝ

def term (c T : ℝ) (f : ℝ → ℝ) (b : ℤ → ℂ) (n : ℤ) (p : P) :=
  f (freq T n * (p.1-c)) * mode (b n) (freq T n) p.2

def wave (c T : ℝ) (f : ℝ → ℝ) (b : ℤ → ℂ) (p : P) : ℝ :=
  ∑' n, term c T f b n p

variable {f : ℝ → ℝ} {b : ℤ → ℂ} {c T : ℝ}

theorem term_bound (c : ℝ) (hf : Cutoff f) (hb : Rapid T b) :
    ∃ u : ℤ → ℝ, Summable u ∧ ∀ n p, ‖term c T f b n p‖ ≤ u n := by
  obtain ⟨B,hB,h⟩ := hf.bound
  refine ⟨_,hb.norm.mul_left B,fun n p => ?_⟩
  rw [term,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (h _) (mode_bound _ _ _) (abs_nonneg _) hB.le

theorem sums (c : ℝ) (hf : Cutoff f) (hb : Rapid T b) (p : P) :
    HasSum (fun n => term c T f b n p) (wave c T f b p) := by
  obtain ⟨u,hu,he⟩ := term_bound c hf hb
  exact (Summable.of_norm_bounded hu (fun n => he n p)).hasSum

theorem term_d (c T : ℝ) (hf : Cutoff f) (b : ℤ → ℂ) (n : ℤ) (p : P) :
    HasFDerivAt (term c T f b n)
      (term c T (deriv f) (grow T b) n p • vx + term c T f (spin T b) n p • vy) p := by
  let k := freq T n
  have hx : HasDerivAt (fun x : ℝ => f (k*(x-c)))
      (deriv f (k*(p.1-c)) * k) p.1 := by
    have hd : HasDerivAt (fun x : ℝ => k*(x-c)) k p.1 := by
      simpa using (((hasDerivAt_id' p.1).sub_const c).const_mul k)
    exact ((hf.smooth.differentiable (by simp) _).hasDerivAt.comp p.1 hd)
  have h₁ := hx.comp_hasFDerivAt (f := Prod.fst) p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have h₂ := (mode_deriv (b n) k p.2).comp_hasFDerivAt (f := Prod.snd) p
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  refine (h₁.mul h₂).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun q => ?_
  simp [term,spin,turn,grow,k,vx,vy,mode_grow]
  ring

theorem wave_d (c : ℝ) (hT : 0 < T) (hf : Cutoff f) (hb : Rapid T b) (p : P) :
    HasFDerivAt (wave c T f b)
      (wave c T (deriv f) (grow T b) p • vx + wave c T f (spin T b) p • vy) p := by
  obtain ⟨u,hu,hu'⟩ := term_bound c hf.step (hb.grow hT)
  obtain ⟨v,hv,hv'⟩ := term_bound c hf (hb.spin hT)
  have ht := (hu.mul_right ‖vx‖).add (hv.mul_right ‖vy‖)
  have hds := ((sums c hf.step (hb.grow hT) p).smul_const vx).add
    ((sums c hf (hb.spin hT) p).smul_const vy)
  refine (hasFDerivAt_tsum ht (term_d c T hf b) ?_ (sums c hf hb p).summable p).congr_fderiv
    hds.tsum_eq
  intro n q
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul]
  exact add_le_add (mul_le_mul_of_nonneg_right (hu' n q) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (hv' n q) (norm_nonneg _))

theorem wave_order (c : ℝ) (hT : 0 < T) (hf : Cutoff f) (hb : Rapid T b) (j : ℕ) :
    ContDiff ℝ j (wave c T f b) := by
  induction j generalizing f b with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr (fun p => (wave_d c hT hf hb p).continuousAt)
  | succ j ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    refine ⟨_,?_,wave_d c hT hf hb⟩
    exact ((ih hf.step (hb.grow hT)).smul contDiff_const).add
      ((ih hf (hb.spin hT)).smul contDiff_const)

theorem wave_smooth (c : ℝ) (hT : 0 < T) (hf : Cutoff f) (hb : Rapid T b) :
    ContDiff ℝ ∞ (wave c T f b) :=
  contDiff_infty.mpr fun j => wave_order c hT hf hb j

theorem wave_periodic (c : ℝ) (hT : 0 < T) (f : ℝ → ℝ) (b : ℤ → ℂ) (x z : ℝ) :
    wave c T f b (x,z+T) = wave c T f b (x,z) := by
  apply tsum_congr
  intro n
  simp only [term,mode_periodic hT (b n) n z]

end Nobili.Vessel
