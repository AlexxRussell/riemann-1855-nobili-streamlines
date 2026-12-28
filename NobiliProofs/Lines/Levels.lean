module

public import NobiliProofs.Lines.Plate
public import NobiliProofs.Lines.Slices
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
# One graph per level

At any positive radius the entire vertical interval is ordered. The
plate value therefore decides whether a level has a point in that column.
-/

open Filter Topology Set
noncomputable section
namespace Nobili

structure Level (v : M → ℝ) (a h c s R : ℝ) (g : ℝ → ℝ) : Prop where
  positive : 0 < R
  side : c = 0 ∨ R < c
  source : g 0 = a
  outlet : g R = 0
  interior : ∀ t ∈ Ioo 0 R, g t ∈ Ioo 0 h
  value : ∀ t ∈ Ioc 0 R, v (t,g t) = s

variable {u v : M → ℝ} {a h c r s R z : ℝ} {g : ℝ → ℝ}

theorem StokesStream.draw (p : StokesStream u v a h c) (hR : 0 < R)
    (hw : c = 0 ∨ R < c) (he : v (R,0) = s) (ht : s < 2) :
    ∃ g, Level v a h c s R g := by
  have hex : ∀ t ∈ Ioo 0 R, ∃ z ∈ Ioo 0 h, v (t,z) = s := by
    intro t hx
    have hl := (p.plate_strict hx.1 hx.2 hw).trans_eq he
    exact p.crossing hx.1 hl ht
  choose! f hf hk using hex
  let g (x : ℝ) := if x = 0 then a else if x = R then 0 else f x
  have hid : ∀ t ∈ Ioo 0 R, g t = f t := by
    intro t ht
    simp only [g, ite_eq_right ht.1.ne', ite_eq_right ht.2.ne]
  refine ⟨g,hR,hw,by simp [g],by simp [g,hR.ne'],?_,?_⟩
  · intro t ht
    rw [hid _ ht]
    exact hf _ ht
  · intro t hmem
    rcases hmem.2.eq_or_lt with heq|hne
    · subst t
      simpa [g,hR.ne'] using he
    · rw [hid t ⟨hmem.1,hne⟩]
      exact hk t ⟨hmem.1,hne⟩

theorem Level.closed_height (l : Level v a h c s R g) (p : StokesStream u v a h c)
    (ht : r ∈ Ioc 0 R) : g r ∈ Icc 0 h := by
  rcases ht.2.eq_or_lt with he|he
  · rw [he,l.outlet]
    exact left_mem_Icc.mpr p.depth.le
  · exact Ioo_subset_Icc_self (l.interior _ ⟨ht.1,he⟩)

theorem Level.exit (l : Level v a h c s R g) : v (R,0) = s := by
  have he := l.value R ⟨l.positive,le_rfl⟩
  rwa [l.outlet] at he

theorem Level.exact (l : Level v a h c s R g) (p : StokesStream u v a h c)
    (hr : 0 < r) (hw : c = 0 ∨ r < c) (hz : z ∈ Ioo 0 h) :
    v (r,z) = s ↔ r < R ∧ z = g r := by
  constructor
  · intro hl
    have hm := p.increasing hr hw
    have hx := hm (left_mem_Icc.mpr p.depth.le) (Ioo_subset_Icc_self hz) hz.1
    have hrR : r < R := by
      by_contra! hb
      have ho := Plate.weak p l.positive hb hw
      exact hx.not_ge ((hl.trans l.exit.symm).le.trans ho)
    have hy : r ∈ Ioc 0 R := ⟨hr,hrR.le⟩
    exact ⟨hrR,hm.injOn (Ioo_subset_Icc_self hz) (l.closed_height p hy)
      (hl.trans (l.value _ hy).symm)⟩
  · rintro ⟨hrR,rfl⟩
    exact l.value r ⟨hr,hrR.le⟩

end Nobili
