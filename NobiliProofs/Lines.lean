module

public import NobiliProofs.Lines.Smooth

@[expose] public section

/-! The entire trajectory, with a unique plate exit and both endpoints. -/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili

theorem all_levels : ∀ (a h c : ℝ) (u v : ℝ × ℝ → ℝ), Nobili.StokesStream u v a h c →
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
  intro a h c u v p
  refine ⟨fun _ _ hr hw hz ht => p.open_range hr hw ⟨hz,ht⟩,?_⟩
  intro s hs ht
  obtain ⟨R,hR,hw,he,huniq⟩ := p.unique_exit hs ht
  obtain ⟨g,l⟩ := p.draw hR hw he ht
  refine ⟨R,hR,hw,huniq,g,l.cont p hs ht,l.source,l.outlet,?_,?_⟩
  · intro r hr hlt
    have hy : r ∈ Ioo 0 R := ⟨hr,hlt⟩
    have hz := l.interior _ hy
    exact ⟨hz.1,hz.2,l.value _ ⟨hr,hlt.le⟩,l.graph p hs ht hy,l.bend p hs ht hy⟩
  · exact fun _ _ hr hw' hz hz' => l.exact p hr hw' ⟨hz,hz'⟩

end Nobili
