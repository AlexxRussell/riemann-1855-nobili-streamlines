module

public import NobiliProofs.Field.Regular

@[expose] public section

/-!
# A stream constructed from the potential

The source estimates and the axis extension were derived separately.
Assemble the equations and boundary data without using any sign result.
-/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili.GreenPotential

variable {u : M → ℝ} {a h c : ℝ}

theorem formula (p : GreenPotential u a h c) (r z : ℝ)
    (hr : 0 < r) (hw : c = 0 ∨ r < c) (hz : 0 ≤ z) (ht : z ≤ h) :
    normalized u h c (r,z) = 2 + ∫ t in z..h, r * fderiv ℝ u (r,t) (1,0) :=
  p.extend_closed hr (weak_side hw) (by rwa [abs_of_nonneg hz])

theorem construct (p : GreenPotential u a h c) :
    StokesStream u (normalized u h c) a h c := by
  obtain ⟨δ,W,e⟩ := p.expansion
  refine ⟨p.height,p.top,p.wall,?_,?_,fun _ h' => p.continuity h',fun _ hp hi => outside hp hi,
    fun _ z hr => p.reflected hr z,?_,?_,⟨_,e.axis p⟩,p.source⟩
  · rintro ⟨r,z⟩ hi
    exact p.regular _ _ hi.1 (weak_side hi.2.2) hi.2.1.le
  · rintro ⟨r,z⟩ hi
    exact (p.raw_smooth hi.1 (weak_side hi.2.2) hi.2.1.le).congr_of_eventuallyEq (interior hi)
  · rintro ⟨r,z⟩ hi
    rw [dr,(interior (u := u) hi).fderiv_eq]
    exact p.raw_dr hi.1 hi.2.2 hi.2.1
  · rintro ⟨r,z⟩ hi
    rw [dz,(interior (u := u) hi).fderiv_eq]
    exact p.raw_dz hi.1 hi.2.2 hi.2.1

theorem positive_curvature (p : GreenPotential u a h c) (r z : ℝ)
    (hr : 0 < r) (hw : c = 0 ∨ r < c) (hz : 0 < z) (ht : z < h) :
    0 < dz (normalized u h c) (r,z) ∧
    0 < numerator (normalized u h c) (r,z) ∧ 0 < kappa (normalized u h c) (r,z) :=
  riemann_nobili a h c u _ p.construct r z hr hw hz ht

end Nobili.GreenPotential
