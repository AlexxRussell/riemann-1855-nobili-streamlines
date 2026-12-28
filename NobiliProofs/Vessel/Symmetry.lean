module

public import NobiliProofs.Vessel.Blend
public import NobiliProofs.Vessel.Side

@[expose] public section

/-!
# The correction theorem for smooth side data

First take the odd part at the plate, which discards the unwanted
constant. Then take the even part at the free surface. The period 4h
ensures that the second projection preserves the first symmetry.
-/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili.Vessel

structure WallData (h : ℝ) (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  odd : ∀ z : ℝ, g (-z) = -g z
  even : ∀ z : ℝ, g (2*h-z) = g z

variable {h c B : ℝ} {g : ℝ → ℝ} {F : M → ℝ}

theorem WallData.periodic (hg : WallData h g) : Function.Periodic g (4*h) := by
  have hh (z : ℝ) : g (z+2*h) = -g z := by
    rw [show z+2*h = 2*h- -z by ring,hg.even,hg.odd]
  intro z
  rw [show z+4*h = z+2*h+2*h by ring,hh,hh,neg_neg]

def oddPart (F : M → ℝ) := blend (-1) 0 F
def adjust (h : ℝ) (F : M → ℝ) := blend 1 (2*h) (oddPart F)

theorem odd_reflect (F : M → ℝ) (r z : ℝ) :
    oddPart F (r,-z) = -oddPart F (r,z) := by
  simp only [oddPart,blend,zero_sub,neg_neg]
  ring

theorem adjust_odd (hp : ∀ r z, F (r,z+4*h) = F (r,z)) (r z : ℝ) :
    adjust h F (r,-z) = -adjust h F (r,z) := by
  have ht (y : ℝ) : F (r,-(y+4*h)) = F (r,-y) := by
    rw [← hp r (-(y+4*h)),show -(y+4*h)+4*h = -y by ring]
  have he (y : ℝ) : oddPart F (r,y+4*h) = oddPart F (r,y) := by
    simp only [oddPart,blend,zero_sub,hp r y,ht y]
  have hm : oddPart F (r,2*h- -z) = -oddPart F (r,2*h-z) := by
    rw [show 2*h- -z = -(2*h-z)+4*h by ring,he,odd_reflect]
  simp only [adjust,blend,hm,odd_reflect]
  ring

theorem adjust_top (hf : ContDiff ℝ ∞ F) (h r : ℝ) : dz (adjust h F) (r,h) = 0 := by
  have hs : ContDiff ℝ ∞ (oddPart F) := blend_smooth _ _ hf
  rw [adjust,blend_z _ _ hs]
  simp [blend,show 2*h-h = h by ring]

theorem adjust_side (hf : ContDiff ℝ ∞ F) (hg : WallData h g)
    (he : ∀ z : ℝ, dr F (c,z) = g z - B) (z : ℝ) : dr (adjust h F) (c,z) = g z := by
  have hs : ContDiff ℝ ∞ (oddPart F) := blend_smooth _ _ hf
  have hm (y : ℝ) : dr (oddPart F) (c,y) = g y := by
    rw [oddPart,blend_x _ _ hf]
    simp only [blend,zero_sub,he,hg.odd]
    ring
  rw [adjust,blend_x _ _ hs]
  simp only [blend,hm,hg.even]
  ring

theorem solve_wall (hc : 0 < c) (hh : 0 < h) (hg : WallData h g) :
    ∃ V : M → ℝ, Correction c V ∧ (∀ r z, V (r,-z) = -V (r,z)) ∧
      (∀ r, dz V (r,h) = 0) ∧ ∀ z, dr V (c,z) = g z := by
  obtain ⟨G,H,B,hp,he⟩ := solve_planar hc (by positivity : 0 < 4*h) hg.smooth hg.periodic
  have hf := hp.correction hc
  refine ⟨adjust h (average G),(hf.project (-1) 0).project 1 (2*h),
    adjust_odd hp.average_periodic,adjust_top hf.smooth h,adjust_side hf.smooth hg (B := B) ?_⟩
  intro z
  rw [average_x hp.first,he]

end Nobili.Vessel
