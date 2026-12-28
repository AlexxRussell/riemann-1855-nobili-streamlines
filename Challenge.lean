module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Riemann's current lines in the Nobili experiment

Use radius r and height z. The grounded plate is z = 0 and the insulating top is z = h.
The electrode is at (0,a), including a = h. A positive c is the insulating wall radius.
The value c = 0 denotes an unbounded slab. The stream is normalized to 2 on the outer
faces. Only positive radii enter the graph and curvature statements.
-/

open scoped ContDiff
noncomputable section
namespace Nobili

/-- A meridian point, with radial coordinate first and height second. -/
abbrev M := ℝ × ℝ

/-- The derivative in the radial coordinate. -/
def dr (v : M → ℝ) (p : M) : ℝ := fderiv ℝ v p (1,0)

/-- The derivative in the vertical coordinate. -/
def dz (v : M → ℝ) (p : M) : ℝ := fderiv ℝ v p (0,1)

/-- The open reflected meridian at positive radius. Zero c means no side wall. -/
def liquid (h c : ℝ) (p : M) : Prop :=
  0 < p.1 ∧ |p.2| < h ∧ (c = 0 ∨ p.1 < c)

/-- At a regular point of the upper axis, (2-v)/(2r²) is smooth in r² and z.
At the outer face it is continuous with zero boundary value. On the source
segment no regularity is prescribed, and the arbitrary axis values can be
chosen even. Values of q at negative squared radii simply provide germs. -/
structure AxisExtension (v q : M → ℝ) (a h : ℝ) : Prop where
  quotient : ∀ r z, 0 < r → v (r,z) = 2 - 2 * r^2 * q (r^2,z)
  even : ∀ z, q (0,-z) = q (0,z)
  cont : ∀ z, a < |z| → ContinuousAt q (0,z)
  smooth : ∀ z, a < |z| → |z| < h → ContDiffAt ℝ ∞ q (0,z)
  outer : ∀ z, a < |z| → h ≤ |z| → q (0,z) = 0

/-- The Stokes equations, regularity and boundary data of a normalized
point current. The estimate is the point-source expansion with bounded
regular part after division by r². Its singular coefficient doubles at
the surface. -/
structure StokesStream (u v : M → ℝ) (a h c : ℝ) : Prop where
  height : 0 < a
  top : a ≤ h
  wall : 0 ≤ c
  potential : ∀ p, liquid h c p → ContDiffAt ℝ ∞ u p
  smooth : ∀ p, liquid h c p → ContDiffAt ℝ ∞ v p
  cont : ∀ p : M, 0 < p.1 → ContinuousAt v p
  outer : ∀ p : M, 0 < p.1 → ¬liquid h c p → v p = 2
  reflect : ∀ r z, 0 < r → v (r,-z) = v (r,z)
  radial_eq : ∀ p, liquid h c p → dr v p = p.1 * dz u p
  vertical_eq : ∀ p, liquid h c p → dz v p = -p.1 * dr u p
  axis : ∃ q, AxisExtension v q a h
  source : ∃ C : ℝ, 1 ≤ C ∧ ∀ r z, liquid h c (r,z) →
    |v (r,z) - (if a = h then 2 else 1) *
      (1 + (|z|-a) / Real.sqrt (r^2 + (|z|-a)^2))| ≤ C * r^2

/-- The axisymmetric Green problem on the reflected layer. The potential is odd
across the plate and has zero normal derivative at the top and any finite wall.
Subtracting the point pole leaves a smooth function of squared radius and height.
The last condition bounds the radial derivative on each strip away from the axis. -/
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

/-- For every source height 0 < a ≤ h and radius parameter c ≥ 0, a Green potential
and normalized stream exist. On the open positive meridian the vertical derivative and
downward curvature are strictly positive. Each interior level is one smooth graph, with
negative second derivative and a continuous extension from the source to its unique exit. -/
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
  sorry

/-- For the slab without a side wall, the alternating series of reflected charges
gives a Green potential. The stream has the same strict curvature and graph conclusions. -/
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
  sorry

/-- Two regular Green potentials with the same data coincide at positive radii
throughout the closed reflected layer, up to and including a finite side wall. -/
theorem potential_unique : ∀ (a h c : ℝ) (u w : ℝ × ℝ → ℝ),
  Nobili.GreenPotential u a h c → Nobili.GreenPotential w a h c →
  ∀ r z : ℝ, 0 < r → (c = 0 ∨ r ≤ c) → |z| ≤ h → u (r,z) = w (r,z) := by
  sorry

/-- Two normalized streams with the same geometry and source agree everywhere
at positive radius, even when their potentials are given separately. -/
theorem stream_unique (a h c : ℝ) (u v u' v' : M → ℝ)
    (s : StokesStream u v a h c) (t : StokesStream u' v' a h c)
    (r z : ℝ) (hr : 0 < r) : v (r,z) = v' (r,z) := by
  sorry

end Nobili
