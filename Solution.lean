module

public import NobiliProofs

@[expose] public section

open scoped ContDiff
noncomputable section
namespace Nobili

theorem all_cylinders : ∀ (a h c : ℝ), 0 < a → a ≤ h → 0 ≤ c →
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
  exact Proof.all_cylinders

theorem open_slab : ∀ (a h : ℝ), 0 < a → a ≤ h →
  ∃ u : ℝ × ℝ → ℝ, Nobili.GreenPotential u a h 0 ∧
  (∀ r z : ℝ, 0 < r →
    u (r,z) = ∑' n : ℤ, (-1 : ℝ) ^ n *
      (1 / Real.sqrt (r^2 + (z - 2*(n:ℝ)*h - a)^2) -
       1 / Real.sqrt (r^2 + (z - 2*(n:ℝ)*h + a)^2))) ∧
  (∀ b : ℝ, 0 < b → ∃ D : ℝ, 0 < D ∧ ∀ r z : ℝ,
    b ≤ r → 0 ≤ z → z ≤ h → |u (r,z)| ≤ D) ∧
  ∃ v : ℝ × ℝ → ℝ,
  (∀ r z : ℝ, 0 < r → 0 ≤ z → z ≤ h →
    v (r,z) = 2 + ∫ t in z..h, r * fderiv ℝ u (r,t) (1,0)) ∧
  Nobili.StokesStream u v a h 0 ∧
  (∀ r z : ℝ, 0 < r → 0 < z → z < h →
    let vr := fderiv ℝ v (r,z) (1,0)
    let vz := fderiv ℝ v (r,z) (0,1)
    let vrr := fderiv ℝ (fun p => fderiv ℝ v p (1,0)) (r,z) (1,0)
    let vrz := fderiv ℝ (fun p => fderiv ℝ v p (0,1)) (r,z) (1,0)
    let vzz := fderiv ℝ (fun p => fderiv ℝ v p (0,1)) (r,z) (0,1)
    let K := vrr * vz ^ 2 - 2 * vrz * vr * vz + vzz * vr ^ 2
    0 < vz ∧ 0 < K ∧ 0 < K / (Real.sqrt (vr ^ 2 + vz ^ 2)) ^ 3) ∧
  (∀ r z : ℝ, 0 < r → 0 < z → z < h →
    0 < v (r,z) ∧ v (r,z) < 2) ∧
  ∀ s : ℝ, 0 < s → s < 2 →
    ∃ R : ℝ, 0 < R ∧
      (∀ r : ℝ, 0 < r → (v (r,0) = s ↔ r = R)) ∧
      ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 R) ∧ g 0 = a ∧ g R = 0 ∧
        (∀ r : ℝ, 0 < r → r < R →
          0 < g r ∧ g r < h ∧ v (r,g r) = s ∧ ContDiffAt ℝ ∞ g r ∧
          deriv (deriv g) r < 0) ∧
        (∀ r z : ℝ, 0 < r → 0 < z → z < h →
          (v (r,z) = s ↔ r < R ∧ z = g r)) := by
  exact Proof.open_slab

theorem potential_unique : ∀ (a h c : ℝ) (u w : ℝ × ℝ → ℝ),
  Nobili.GreenPotential u a h c → Nobili.GreenPotential w a h c →
  ∀ r z : ℝ, 0 < r → (c = 0 ∨ r ≤ c) → |z| ≤ h → u (r,z) = w (r,z) := by
  exact Proof.potential_unique

theorem stream_unique (a h c : ℝ) (u v u' v' : M → ℝ)
    (s : StokesStream u v a h c) (t : StokesStream u' v' a h c)
    (r z : ℝ) (hr : 0 < r) : v (r,z) = v' (r,z) := by
  exact Proof.stream_unique a h c u v u' v' s t r z hr

end Nobili

#print axioms Nobili.all_cylinders
#print axioms Nobili.open_slab
#print axioms Nobili.potential_unique
#print axioms Nobili.stream_unique
