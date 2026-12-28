module

public import NobiliProofs.Vessel.Wave
public import NobiliProofs.Nobili.Meridian

@[expose] public section

/-!
# Planar harmonic pair

On the entire left half-plane the extension and its quadrature
component satisfy the Cauchy-Riemann equations, with the second
component taken to be minus the harmonic conjugate.
-/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili.Vessel

structure Planar (c T : ℝ) (G H : M → ℝ) : Prop where
  first : ContDiff ℝ ∞ G
  second : ContDiff ℝ ∞ H
  periodic : ∀ x z, G (x,z+T) = G (x,z)
  hx : ∀ p : M, p.1 ≤ c → dr H p = dz G p
  hz : ∀ p : M, p.1 ≤ c → dz H p = -dr G p
  harmonic : ∀ p : M, p.1 ≤ c → dr (dr G) p + dz (dz G) p = 0

variable {f : ℝ → ℝ} {b : ℤ → ℂ} {c T : ℝ}

theorem wave_x (c : ℝ) (hT : 0 < T) (hf : Cutoff f) (hb : Rapid T b) :
    dr (wave c T f b) = wave c T (deriv f) (grow T b) := by
  funext p
  rw [dr,(wave_d c hT hf hb p).fderiv]
  simp [vx,vy]

theorem wave_z (c : ℝ) (hT : 0 < T) (hf : Cutoff f) (hb : Rapid T b) :
    dz (wave c T f b) = wave c T f (spin T b) := by
  funext p
  rw [dz,(wave_d c hT hf hb p).fderiv]
  simp [vx,vy]

theorem wave_match (hT : 0 < T) (hf : Cutoff f) (b : ℤ → ℂ) {p : M} (hp : p.1 ≤ c) :
    wave c T f b p = wave c T cap b p := by
  apply tsum_congr
  intro n
  have h : freq T n * (p.1-c) < 1 :=
    lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (omega_nonneg hT n)
      (sub_nonpos.mpr hp)) zero_lt_one
  rw [term,term,hf.left _ h,cap_ok.left _ h]

theorem wave_neg (c T : ℝ) (f : ℝ → ℝ) (b : ℤ → ℂ) (p : M) :
    wave c T f (-b) p = -wave c T f b p := by
  rw [wave,wave,← tsum_neg]
  apply tsum_congr
  intro n
  simp [term,mode]
  ring

theorem spin_turn (T : ℝ) (b : ℤ → ℂ) : spin T (turn b) = -grow T b := by
  funext n
  simp only [spin,grow,turn,Pi.neg_apply,← mul_assoc Complex.I,Complex.I_mul_I]
  ring

theorem spin_spin (T : ℝ) (b : ℤ → ℂ) : spin T (spin T b) = -grow T (grow T b) := by
  funext n
  simp only [spin,grow,turn,Pi.neg_apply]
  rw [mul_left_comm Complex.I (freq T n : ℂ),← mul_assoc Complex.I,Complex.I_mul_I]
  ring

theorem wave_planar (c : ℝ) (hT : 0 < T) (hb : Rapid T b) :
    Planar c T (wave c T cap b) (wave c T cap (turn b)) := by
  refine ⟨wave_smooth c hT cap_ok hb,wave_smooth c hT cap_ok hb.turn,
    wave_periodic c hT cap b,?_,?_,?_⟩
  · intro p hp
    rw [wave_x c hT cap_ok hb.turn,wave_z c hT cap_ok hb]
    exact wave_match hT cap_ok.step _ hp
  · intro p hp
    rw [wave_z c hT cap_ok hb.turn,wave_x c hT cap_ok hb,spin_turn,wave_neg,
      wave_match hT cap_ok.step _ hp]
  · intro p hp
    rw [wave_x c hT cap_ok hb,wave_x c hT cap_ok.step (hb.grow hT),
      wave_z c hT cap_ok hb,wave_z c hT cap_ok (hb.spin hT),spin_spin,wave_neg,
      wave_match hT cap_ok.step.step _ hp,add_neg_cancel]

end Nobili.Vessel
