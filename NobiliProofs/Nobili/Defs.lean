module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The lifted boundary value problem

The space has four transverse coordinates and one axial coordinate. The Laplacian
uses actual second derivatives along its five coordinate axes. The normalization
is such that stream values run from 0 to 2. A radius of 0 denotes the open slab.
-/

open Filter Topology
noncomputable section
namespace Nobili

abbrev X := EuclideanSpace ℝ (Fin 4)
abbrev E := X × ℝ
abbrev Axis := Option (Fin 4)

def unit : Axis → E
  | none => (0, 1)
  | some i => (EuclideanSpace.single i 1, 0)

def line (P : E) (i : Axis) (t : ℝ) : E := P + t • unit i

def Jet (f : ℝ → ℝ) (b c : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ᶠ t in 𝓝 0, HasDerivAt f (g t) t) ∧ g 0 = b ∧ HasDerivAt g c 0

def Trace (H : E → ℝ) (P : E) (l : ℝ) : Prop :=
  ∃ b c : Axis → ℝ, (∀ i, Jet (fun t => H (line P i t)) (b i) (c i)) ∧ ∑ i, c i = l

def seg (a : ℝ) (P : E) : Prop := P.1 = 0 ∧ |P.2| ≤ a

def innerCyl (h c : ℝ) (P : E) : Prop :=
  |P.2| < h ∧ (c = 0 ∨ ‖P.1‖ < c)

def reg (a h c : ℝ) (P : E) : Prop := innerCyl h c P ∧ ¬ seg a P

def rad (a : ℝ) (P : E) : ℝ := Real.sqrt (‖P.1‖ ^ 2 + (P.2 - a) ^ 2)

def barrier (a h : ℝ) (P : E) : ℝ :=
  1 + h ^ 2 - P.2 ^ 2 + 1 / rad a P ^ 3 + 1 / rad (-a) P ^ 3

def pert (H : E → ℝ) (a h ε : ℝ) (P : E) : ℝ :=
  (1 + ε) * H P + ε * barrier a h P

def cost (H : E → ℝ) (P : E) : ℝ := (Real.sqrt (H P))⁻¹

def epi (H : E → ℝ) (a : ℝ) (P : E) (u : ℝ) : Prop :=
  0 ≤ u ∧ (seg a P ∨ 1 ≤ u ^ 2 * H P)

def mid (P Q : E) : E := (2 : ℝ)⁻¹ • (P + Q)

def stream (H : E → ℝ) (P : E) : ℝ := 2 - 2 * ‖P.1‖ ^ 2 * H P

/-- Off the segment the positive harmonic function is extended by zero outside
the cylinder. The last three bounds record the radial majorant, endpoint
growth from outside the segment, and the order of the regular remainder.
Values assigned on the segment do not enter these hypotheses. -/
structure Profile (H : E → ℝ) (a h c : ℝ) : Prop where
  height : 0 < a
  top : a ≤ h
  wall : 0 ≤ c
  cont : ∀ P, ¬ seg a P → ContinuousAt H P
  pos : ∀ P, reg a h c P → 0 < H P
  outer : ∀ P, ¬ innerCyl h c P → ¬ seg a P → H P = 0
  harmonic : ∀ P, reg a h c P → Trace H P 0
  majorant : ∀ P, reg a h c P → ‖P.1‖ ^ 2 * H P ≤ 1
  growth : ∃ k : ℝ, 1 ≤ k ∧
    (∀ P, reg a h c P → (max 0 (|P.2| - a)) ^ 2 * H P ≤ k ^ 2) ∧
    (∀ P, reg a h c P → |P.2| ≤ a →
      1 / ‖P.1‖ ^ 2 - H P ≤ k * (1 + 1 / rad a P ^ 2 + 1 / rad (-a) P ^ 2))

end Nobili
