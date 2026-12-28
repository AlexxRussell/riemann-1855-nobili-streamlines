module

public import NobiliProofs.Nobili.Defs
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

/-! Scalar inequalities for the strong minimum principle proof. -/

noncomputable section
namespace Nobili

theorem power_discriminant {b c s x y : ℝ} (hs : 0 < s)
    (hx : x = -(b / (2*s)) / s ^ 2)
    (hy : y = 3 * x ^ 2 / s⁻¹ - c * (s⁻¹)^3 / 2) (hn : 0 ≤ y) :
    0 ≤ 3 * b ^ 2 - 2 * s ^ 2 * c := by
  have id : 3 * b ^ 2 - 2 * s ^ 2 * c = 4 * s ^ 5 * y := by
    rw [hy,hx]
    field_simp
    ring
  rw [id]
  positivity

theorem polar_bound {a b c : ℝ} (h : ∀ t, 0 ≤ a * (t * t) + 2 * b * t + c) :
    b ^ 2 ≤ a * c := by
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith

/-- A positive multiple of L dominates the sum of a squared first
variation and a nonnegative test for convexity. -/
theorem majorize_variation {r μ A B : ℝ} (hk : 4 ≤ 2 * r * μ) :
    3 * A ^ 2 - 2 * r * B + A ^ 2 ≤ 2 * r * (μ * A ^ 2 - B) := by
  linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg A)]

theorem variation_nonneg {r μ A B : ℝ} (hr : 0 < r) (hk : 4 ≤ 2 * r * μ)
    (hq : 0 ≤ 3 * A ^ 2 - 2 * r * B) : 0 ≤ μ * A ^ 2 - B := by
  have h₁ := (add_nonneg hq (sq_nonneg A)).trans (majorize_variation hk)
  exact nonneg_of_mul_nonneg_right h₁ (by positivity : 0 < 2 * r)

theorem vanishing_test {r μ A B : ℝ} (hk : 4 ≤ 2 * r * μ)
    (hq : 0 ≤ 3 * A ^ 2 - 2 * r * B) (he : μ * A ^ 2 - B = 0) :
    A = 0 ∧ B = 0 := by
  have hv := majorize_variation (A := A) (B := B) hk
  rw [he,mul_zero] at hv
  have hA : A = 0 := by nlinarith only [hq, hv, sq_nonneg A]
  simp [hA] at he
  exact ⟨hA, he⟩

/-- The Cauchy inequality for the Hessian of the reciprocal square root
bounds each derivative of the harmonic first variation by an explicit
multiple of L. No lower bound for the smallest eigenvalue is used. -/
theorem variation_gradient {r μ A B u v w : ℝ} (hr : 0 < r) (hk : 4 ≤ 2 * r * μ)
    (hq : 0 ≤ 3 * A ^ 2 - 2 * r * B) (hv : 0 ≤ v)
    (hc : (3 * u * A - 2 * r * w) ^ 2 ≤ v * (3 * A ^ 2 - 2 * r * B)) :
    w ^ 2 ≤ (18 * u ^ 2 + 2 * v) / (2 * r) * (μ * A ^ 2 - B) := by
  have hd := majorize_variation (A := A) (B := B) hk
  have h₁ := mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left hq).trans hd) (sq_nonneg u)
  have h₂ := mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (sq_nonneg A)).trans hd) hv
  have he := sq_nonneg (3*u*A + (3*u*A-2*r*w))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2*r)]
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * r by positivity)).mp
  linarith only [h₁,h₂,hc,he]

end Nobili
