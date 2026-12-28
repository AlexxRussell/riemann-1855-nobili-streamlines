module

public import NobiliProofs.Lines.Unique
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
At fixed positive radius the stream increases strictly on the closed
vertical interval. The endpoint values describe the whole range.
-/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili

variable {u v : M → ℝ} {a h c r z s : ℝ}

theorem column (hz : z ∈ Ioo 0 h) (hr : 0 < r) (hw : c = 0 ∨ r < c) :
    liquid h c (r,z) := ⟨hr,by change |z| < h; rw [abs_of_pos hz.1]; exact hz.2,hw⟩

theorem StokesStream.column_cont (p : StokesStream u v a h c) (hr : 0 < r) :
    Continuous (fun z => v (r,z)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (p.cont (r,z) hr).comp (f := fun y => (r,y))
    (continuousAt_const.prodMk continuousAt_id)

theorem StokesStream.increasing (p : StokesStream u v a h c)
    (hr : 0 < r) (hw : c = 0 ∨ r < c) :
    StrictMonoOn (fun z => v (r,z)) (Icc 0 h) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc ..) (p.column_cont hr).continuousOn ?_
  rw [interior_Icc]
  intro z hz
  have hi := column hz hr hw
  have hv := (p.smooth _ hi).differentiableAt (by simp)
  have hx : HasDerivAt (fun y => (r,y)) (0,1) z :=
    (hasDerivAt_const z r).prodMk (hasDerivAt_id' z)
  have hd : HasDerivAt (fun y => v (r,y)) (dz v (r,z)) z :=
    hv.hasFDerivAt.comp_hasDerivAt z hx
  rw [hd.deriv]
  exact (p.signs _ hi hz.1).1

theorem StokesStream.open_range (p : StokesStream u v a h c)
    (hr : 0 < r) (hw : c = 0 ∨ r < c) (hz : z ∈ Ioo 0 h) :
    0 < v (r,z) ∧ v (r,z) < 2 := by
  have hm := p.increasing hr hw (left_mem_Icc.mpr p.depth.le) (Ioo_subset_Icc_self hz) hz.1
  exact ⟨lt_of_le_of_lt (p.range (p.plate hr hw)).1 hm,(p.range (column hz hr hw)).2⟩

theorem StokesStream.crossing (p : StokesStream u v a h c)
    (hr : 0 < r) (hb : v (r,0) < s) (ht : s < 2) :
    ∃ z ∈ Ioo 0 h, v (r,z) = s := by
  have h₁ : s < v (r,h) := by rwa [p.roof hr]
  have hx := intermediate_value_Icc p.depth.le (p.column_cont hr).continuousOn
  obtain ⟨z,hz,he⟩ := hx (show s ∈ Icc (v (r,0)) (v (r,h)) from ⟨hb.le,h₁.le⟩)
  change v (r,z) = s at he
  refine ⟨z,⟨hz.1.lt_of_ne ?_,hz.2.lt_of_ne ?_⟩,he⟩
  · intro h0
    subst z
    exact hb.ne he
  · intro h0
    subst z
    exact h₁.ne he.symm

end Nobili
