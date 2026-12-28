module

public import NobiliProofs.Nobili.Smooth

@[expose] public section

/-!
# A classical point current

The plate is reflected to negative heights. Horizontal radius is the norm of
four Cartesian coordinates. Restricting the transverse variable to any ray
gives the usual physical meridian with radial variable r. The transverse
identities below are the Cartesian version of v_r = r u_z and v_z = -r u_r.

H is a smooth extension of the normalized stream quotient (2-v)/(2r²)
through the regular axis, with continuous zero data on the outer faces
away from the source. No positivity, harmonicity, monotonicity or curvature
of H is part of the definition.
-/

open Filter Topology
open scoped ContDiff
noncomputable section
namespace Nobili

def poleStream (a h : ℝ) (P : E) : ℝ :=
  (if a = h then 2 else 1) * (1 + (|P.2|-a) / Real.sqrt (‖P.1‖ ^ 2 + (|P.2|-a) ^ 2))

def radialWall (h : ℝ) (P : E) : ℝ :=
  1 + 5 * h^2 + ‖P.1‖^2 - 5 * P.2^2 + 1 / ‖P.1‖^2

structure Current (U H : E → ℝ) (a h c : ℝ) : Prop where
  height : 0 < a
  top : a ≤ h
  wall : 0 ≤ c
  smooth : ∀ P, reg a h c P → ContDiffAt ℝ ∞ H P
  potential : ∀ P, innerCyl h c P → P.1 ≠ 0 → ContDiffAt ℝ ∞ U P
  cont : ∀ P, ¬seg a P → ContinuousAt H P
  outer : ∀ P, ¬innerCyl h c P → ¬seg a P → H P = 0
  reflect : ∀ x z, H (x,-z) = H (x,z)
  transverse : ∀ P, innerCyl h c P → P.1 ≠ 0 → ∀ i,
    first (stream H) P (unit (some i)) = P.1 i * first U P (unit none)
  vertical : ∀ P, innerCyl h c P → P.1 ≠ 0 →
    first (stream H) P (unit none) = -first U P (P.1,0)
  remainder : ∃ C : ℝ, 1 ≤ C ∧ ∀ P, innerCyl h c P → P.1 ≠ 0 →
    |stream H P - poleStream a h P| ≤ C * ‖P.1‖ ^ 2

end Nobili
