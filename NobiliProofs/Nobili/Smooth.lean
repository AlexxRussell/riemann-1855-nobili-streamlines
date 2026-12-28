module

public import NobiliProofs.Nobili.Base
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Tactic.Module

@[expose] public section

/-! Smooth harmonic fields and dilations about a point on the axis. -/

open Filter Topology
open scoped ContDiff
noncomputable section
namespace Nobili

def first (H : E → ℝ) (P U : E) : ℝ := fderiv ℝ H P U

def second (H : E → ℝ) (P U V : E) : ℝ := fderiv ℝ (fderiv ℝ H) P U V

def ray (d : ℝ) (P : E) : E := P + ((0 : X), d)

def expand (d : ℝ) (H : E → ℝ) (P : E) : ℝ := first H P (ray d P)

def field (d : ℝ) (H : E → ℝ) (P : E) : ℝ := expand d H P + 2 * H P

def secondField (d : ℝ) (H : E → ℝ) (P : E) : ℝ :=
  expand d (field d H) P + 3 * field d H P

def RegularField (H : E → ℝ) (S : Set E) : Prop :=
  ∀ P ∈ S, ContDiffAt ℝ ∞ H P ∧ Trace H P 0

def path (P U : E) (t : ℝ) : E := P + t • U

def rayStream (H : E → ℝ) (d : ℝ) (P : E) (t : ℝ) : ℝ :=
  stream H (path P (ray d P) t)

end Nobili
