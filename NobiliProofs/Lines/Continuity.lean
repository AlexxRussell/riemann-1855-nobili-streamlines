module

public import NobiliProofs.Lines.Levels

@[expose] public section

/-!
# Continuity up to the two endpoints

A comparison at a fixed height needs only the limiting values at that
height. This also deals with the corner source when a = h.
-/

open Filter Topology Set
noncomputable section
namespace Nobili

variable {u v : M → ℝ} {a h c r s R z : ℝ} {g : ℝ → ℝ}

private theorem Level.lower (l : Level v a h c s R g) (p : StokesStream u v a h c)
    (hr : r ∈ Ioc 0 R) (hz : z ∈ Icc 0 h) (hb : v (r,z) < s) : z < g r := by
  by_contra! he
  have hm := (p.increasing hr.1 (inside_left hr.2 l.side)).monotoneOn
  have hh : v (r,g r) ≤ v (r,z) := hm (l.closed_height p hr) hz he
  exact hb.not_ge ((l.value _ hr).symm.le.trans hh)

private theorem Level.upper (l : Level v a h c s R g) (p : StokesStream u v a h c)
    (hr : r ∈ Ioc 0 R) (hz : z ∈ Icc 0 h) (hb : s < v (r,z)) : g r < z := by
  by_contra! he
  have hm := (p.increasing hr.1 (inside_left hr.2 l.side)).monotoneOn
  have hh : v (r,z) ≤ v (r,g r) := hm hz (l.closed_height p hr) he
  exact hb.not_ge (hh.trans (l.value _ hr).le)

theorem Level.start_cont (l : Level v a h c s R g) (p : StokesStream u v a h c)
    (hs : 0 < s) (ht : s < 2) : ContinuousWithinAt g (Ici 0) 0 := by
  apply continuousWithinAt_Ioi_iff_Ici.mp
  have hm : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc 0 R := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds l.positive)]
      with t ht hr using ⟨ht,le_of_lt hr⟩
  rw [ContinuousWithinAt,l.source]
  apply tendsto_order.mpr
  constructor
  · intro z hz
    rcases lt_or_ge z 0 with hn|hn
    · filter_upwards [hm] with t he using hn.trans_le (l.closed_height p he).1
    · have hl := (p.below_limit hn hz).eventually (gt_mem_nhds hs)
      filter_upwards [hm,hl] with t he hh using l.lower p he ⟨hn,hz.le.trans p.top⟩ hh
  · intro z hz
    rcases lt_or_ge h z with hn|hn
    · filter_upwards [hm] with t he using ((l.closed_height p he).2.trans_lt hn)
    · rcases hn.eq_or_lt with he|he
      · subst z
        filter_upwards [hm] with t hh
        exact l.upper p hh (right_mem_Icc.mpr p.depth.le) (by rwa [p.roof hh.1])
      · have hl := (p.above_limit hz he).eventually (lt_mem_nhds ht)
        filter_upwards [hm,hl] with t he' hh using l.upper p he' ⟨(p.height.trans hz).le,hn⟩ hh

theorem Level.cont (l : Level v a h c s R g) (p : StokesStream u v a h c)
    (hs : 0 < s) (ht : s < 2) : ContinuousOn g (Icc 0 R) := by
  intro r hr
  rcases hr.1.eq_or_lt with he|he
  · subst r
    exact (l.start_cont p hs ht).mono Icc_subset_Ici_self
  have hmem : r ∈ Ioc 0 R := ⟨he,hr.2⟩
  have hm : ∀ᶠ t in 𝓝[Icc 0 R] r, t ∈ Ioc 0 R := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds he)]
      with t ht h using ⟨h,ht.2⟩
  have hc (z : ℝ) : Tendsto (fun t => v (t,z)) (𝓝[Icc 0 R] r) (𝓝 (v (r,z))) :=
    ((p.cont (r,z) he).comp (f := fun t => (t,z))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have hi := p.increasing he (inside_left hr.2 l.side)
  have hg := l.closed_height p hmem
  apply tendsto_order.mpr
  constructor
  · intro z hz
    rcases lt_or_ge z 0 with hn|hn
    · filter_upwards [hm] with t he' using hn.trans_le (l.closed_height p he').1
    · have h₁ : z ∈ Icc 0 h := ⟨hn,hz.le.trans hg.2⟩
      have h₂ : v (r,z) < s := (hi h₁ hg hz).trans_eq (l.value _ hmem)
      filter_upwards [hm,(hc z).eventually (gt_mem_nhds h₂)] with t he' hh
      exact l.lower p he' h₁ hh
  · intro z hz
    rcases lt_or_ge h z with hn|hn
    · filter_upwards [hm] with t he' using ((l.closed_height p he').2.trans_lt hn)
    · have h₁ : z ∈ Icc 0 h := ⟨hg.1.trans hz.le,hn⟩
      have h₂ : s < v (r,z) := (l.value _ hmem).symm.trans_lt (hi hg h₁ hz)
      filter_upwards [hm,(hc z).eventually (lt_mem_nhds h₂)] with t he' hh
      exact l.upper p he' h₁ hh

end Nobili
