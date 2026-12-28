module

public import NobiliProofs.Nobili
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# The Green problem

The point source has height a and the plate lies at z = 0. A radius c = 0
denotes the infinite slab. Reflect the potential oddly through the plate.
Use a smooth extension through the top and any outer rim off the axis.
The pole condition subtracts only the fundamental solution in the original
half, leaving a smooth function of squared radius and height there.

The potential is the only input field. No sign, streamline or auxiliary
harmonic function appears in its hypotheses.
-/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili

structure GreenPotential (u : M → ℝ) (a h c : ℝ) : Prop where
  height : 0 < a
  top : a ≤ h
  wall : 0 ≤ c
  regular : ∀ r z : ℝ, 0 < r → (c = 0 ∨ r ≤ c) → |z| ≤ h →
    ContDiffAt ℝ ∞ u (r,z)
  laplace : ∀ r z : ℝ, 0 < r → (c = 0 ∨ r < c) → |z| < h →
    dr (dr u) (r,z) + dr u (r,z) / r + dz (dz u) (r,z) = 0
  grounded : ∀ r z : ℝ, 0 < r → (c = 0 ∨ r < c) → |z| ≤ h →
    u (r,-z) = -u (r,z)
  surface : ∀ r : ℝ, 0 < r → (c = 0 ∨ r < c) → dz u (r,h) = 0
  side : 0 < c → ∀ z : ℝ, |z| ≤ h → dr u (c,z) = 0
  pole : ∃ δ : ℝ, 0 < δ ∧ (c = 0 ∨ δ < c) ∧ ∃ W : M → ℝ,
    (∀ t z : ℝ, 0 ≤ t → t ≤ δ^2 → 0 ≤ z → z ≤ h → ContDiffAt ℝ ∞ W (t,z)) ∧
    ∀ r z : ℝ, 0 < r → r < δ → 0 ≤ z → z ≤ h →
      u (r,z) = (if a = h then 2 else 1) / Real.sqrt (r^2 + (z-a)^2) + W (r^2,z)
  far : ∀ b : ℝ, 0 < b → ∃ D : ℝ, 1 ≤ D ∧ ∀ r z : ℝ,
    b ≤ r → (c = 0 ∨ r < c) → 0 ≤ z → z ≤ h → |dr u (r,z)| ≤ D

namespace GreenPotential

def raw (u : M → ℝ) (h : ℝ) (p : M) : ℝ :=
  2 + ∫ t in p.2..h, p.1 * dr u (p.1,t)

def normalized (u : M → ℝ) (h c : ℝ) (p : M) : ℝ :=
  if |p.2| < h ∧ (c = 0 ∨ p.1 < c) then raw u h p else 2

end GreenPotential
end Nobili
