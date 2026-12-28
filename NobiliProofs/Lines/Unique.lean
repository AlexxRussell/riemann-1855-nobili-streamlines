module

public import NobiliProofs.Nobili

@[expose] public section

/-!
# Uniqueness of the normalized stream

For two sources with the same parameters, the difference of the lifted
harmonic functions is bounded, even near the source segment. Applying
the punctured minimum principle twice proves identity for every r > 0.
No behavior at the puncture itself has to be inferred.
-/

open Filter Topology Set
noncomputable section
namespace Nobili

variable {a h c r z : ℝ} {U H U' H' : E → ℝ} {u v u' v' : M → ℝ}

private theorem above (p : Current U H a h c) (p' : Current U' H' a h c)
    (P : E) (hp : P.1 ≠ 0) (hi : innerCyl h c P) : H' P ≤ H P := by
  obtain ⟨A,_,ha⟩ := p.remainder
  obtain ⟨B,_,hb⟩ := p'.remainder
  rw [← sub_nonneg]
  refine punctured_minimum (F := fun Q => H Q - H' Q) (k := (A+B)/2)
    (fun X hx => (p.cont X (fun j => hx j.1)).sub (p'.cont X (fun j => hx j.1)))
    ?_ ?_ ?_ hp hi
  · intro X hx hi
    simp only [p.outer X hi (fun j => hx j.1),p'.outer X hi (fun j => hx j.1),sub_self,le_refl]
  · intro X hx hi
    have h₁ := (abs_le.mp (ha X hi hx)).2
    have h₂ := (abs_le.mp (hb X hi hx)).1
    unfold stream at h₁ h₂
    have hr := sq_pos_of_pos (norm_pos_iff.mpr hx)
    apply le_of_mul_le_mul_right _ hr
    linarith only [h₁,h₂]
  · intro X hx hi
    have hj : reg a h c X := ⟨hi,fun j => hx j.1⟩
    simpa only [mul_zero, zero_add, neg_one_mul, sub_eq_add_neg] using
      (p.harmonic X hj).add ((p'.harmonic X hj).scale (-1))

theorem Proof.stream_unique (a h c : ℝ) (u v u' v' : M → ℝ)
    (s : StokesStream u v a h c) (t : StokesStream u' v' a h c)
    (r z : ℝ) (hr : 0 < r) : v (r,z) = v' (r,z) := by
  by_cases hi : liquid h c (r,z)
  · obtain ⟨q,e⟩ := s.axis
    obtain ⟨q',e'⟩ := t.axis
    have hp := embed_nonzero (p := (r,z)) hr
    have hh := embed_inside hi
    have hpq := s.current e
    have hpq' := t.current e'
    have he := le_antisymm (above hpq' hpq _ hp hh) (above hpq hpq' _ hp hh)
    rw [(e.restrict (p := (r,z)) hr).self_of_nhds,(e'.restrict (p := (r,z)) hr).self_of_nhds]
    simp only [Function.comp_apply,stream,he]
  · exact (s.outer _ hr hi).trans (t.outer _ hr hi).symm

theorem StokesStream.range (s : StokesStream u v a h c)
    (hi : liquid h c (r,z)) : 0 ≤ v (r,z) ∧ v (r,z) < 2 := by
  obtain ⟨q,e⟩ := s.axis
  have hp := embed_nonzero hi.1
  have hh := embed_inside hi
  have hj : reg a h c (embed (r,z)) := ⟨hh,fun j => hp j.1⟩
  have p := (s.current e).profile
  have hm := p.majorant _ hj
  have hu := mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hp)) (p.pos _ hj)
  rw [(e.restrict hi.1).self_of_nhds]
  simp only [Function.comp_apply,stream]
  constructor <;> linarith only [hm,hu]

theorem StokesStream.depth (s : StokesStream u v a h c) : 0 < h := s.height.trans_le s.top

theorem StokesStream.plate (s : StokesStream u v a h c) (hr : 0 < r)
    (hw : c = 0 ∨ r < c) : liquid h c (r,0) :=
  ⟨hr,by simpa using s.depth,hw⟩

theorem StokesStream.roof (s : StokesStream u v a h c) (hr : 0 < r) :
    v (r,h) = 2 := by
  apply s.outer _ hr
  intro hh
  have hl : |h| < h := hh.2.1
  exact (not_lt_of_ge (le_abs_self h)) hl

theorem inside_left {t R c : ℝ} (ht : t ≤ R) (hw : c = 0 ∨ R < c) :
    c = 0 ∨ t < c := hw.imp_right (lt_of_le_of_lt ht)

end Nobili
