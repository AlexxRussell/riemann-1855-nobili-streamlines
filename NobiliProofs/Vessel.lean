module

public import NobiliProofs.Vessel.Existence
public import NobiliProofs.Vessel.Unique
public import NobiliProofs.Slab

@[expose] public section

/-!
# From dimensions alone to every current line

This theorem includes both electrode positions. A zero radius parameter
denotes the unbounded slab. Every positive value is a finite side wall.
-/

open scoped ContDiff
noncomputable section
namespace Nobili

theorem Proof.all_cylinders : ∀ (a h c : ℝ), 0 < a → a ≤ h → 0 ≤ c →
  ∃ u : ℝ × ℝ → ℝ, Nobili.GreenPotential u a h c ∧
  (∀ b : ℝ, 0 < b → ∃ D : ℝ, 0 < D ∧ ∀ r z : ℝ,
    b ≤ r → (c = 0 ∨ r < c) → 0 ≤ z → z ≤ h → |u (r,z)| ≤ D) ∧
  ∃ v : ℝ × ℝ → ℝ,
  (∀ r z : ℝ, 0 < r → (c = 0 ∨ r < c) → 0 ≤ z → z ≤ h →
    v (r,z) = 2 + ∫ t in z..h, r * fderiv ℝ u (r,t) (1,0)) ∧
  Nobili.StokesStream u v a h c ∧
  (∀ r z : ℝ, 0 < r → (c = 0 ∨ r < c) → 0 < z → z < h →
    let vr := fderiv ℝ v (r,z) (1,0)
    let vz := fderiv ℝ v (r,z) (0,1)
    let vrr := fderiv ℝ (fun p => fderiv ℝ v p (1,0)) (r,z) (1,0)
    let vrz := fderiv ℝ (fun p => fderiv ℝ v p (0,1)) (r,z) (1,0)
    let vzz := fderiv ℝ (fun p => fderiv ℝ v p (0,1)) (r,z) (0,1)
    let K := vrr * vz ^ 2 - 2 * vrz * vr * vz + vzz * vr ^ 2
    0 < vz ∧ 0 < K ∧ 0 < K / (Real.sqrt (vr ^ 2 + vz ^ 2)) ^ 3) ∧
  (∀ r z : ℝ, 0 < r → (c = 0 ∨ r < c) → 0 < z → z < h →
    0 < v (r,z) ∧ v (r,z) < 2) ∧
  ∀ s : ℝ, 0 < s → s < 2 →
    ∃ R : ℝ, 0 < R ∧ (c = 0 ∨ R < c) ∧
      (∀ r : ℝ, 0 < r → (c = 0 ∨ r < c) → (v (r,0) = s ↔ r = R)) ∧
      ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 R) ∧ g 0 = a ∧ g R = 0 ∧
        (∀ r : ℝ, 0 < r → r < R →
          0 < g r ∧ g r < h ∧ v (r,g r) = s ∧ ContDiffAt ℝ ∞ g r ∧
          deriv (deriv g) r < 0) ∧
        (∀ r z : ℝ, 0 < r → (c = 0 ∨ r < c) → 0 < z → z < h →
          (v (r,z) = s ↔ r < R ∧ z = g r)) := by
  intro a h c ha hah hc
  obtain ⟨u,hg,hb⟩ := Vessel.exists_potential a h c ha hah hc
  exact ⟨u,hg,hb,green_lines a h c u hg⟩

end Nobili
