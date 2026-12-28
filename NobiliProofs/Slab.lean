module

public import NobiliProofs.Slab.Solution
public import NobiliProofs.Field

@[expose] public section

/-! The full potential, stream and graph theorem in the unbounded slab. -/

open Filter Topology
open scoped ContDiff
noncomputable section
namespace Nobili

theorem Proof.open_slab : ∀ (a h : ℝ), 0 < a → a ≤ h →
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
  intro a h ha hah
  obtain ⟨u,hg,hform,hb⟩ := Images.exists_slab a h ha hah
  refine ⟨u,hg,hform,hb,?_⟩
  simpa only [true_or,eq_self, true_implies, true_and] using
    green_lines a h 0 u hg

end Nobili
