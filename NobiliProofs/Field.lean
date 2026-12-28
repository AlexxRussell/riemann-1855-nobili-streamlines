module

public import NobiliProofs.Field.Assemble
public import NobiliProofs.Lines

@[expose] public section

/-!
# Riemann's streamline theorem from the Green potential

The stream is produced here. This is a conditional theorem about the
classical Green problem. The analytic existence and elliptic regularity
of its solution are proved in the paper.
-/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili

theorem green_lines : ∀ (a h c : ℝ) (u : ℝ × ℝ → ℝ), Nobili.GreenPotential u a h c →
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
  intro a h c u p
  exact ⟨GreenPotential.normalized u h c,p.formula,p.construct,p.positive_curvature,
    all_levels a h c u _ p.construct⟩

end Nobili
