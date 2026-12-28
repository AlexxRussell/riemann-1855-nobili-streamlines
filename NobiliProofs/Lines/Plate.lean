module

public import NobiliProofs.Lines.Chord
public import NobiliProofs.Lines.Far

@[expose] public section

/-!
# Strict plate order and the exit point

A flat interval of the nondecreasing plate value would give a dilation
ray along which the stream is constant. The strict curvature theorem of
the lifted problem applies at height zero and rules this out.
-/

open Filter Topology Set
noncomputable section
namespace Nobili

variable {a h c r R s t : ℝ} {u v : M → ℝ}

private theorem ray_plate (t d : ℝ) :
    path (embed (t,0)) (ray 0 (embed (t,0))) d = embed (t+d*t,0) := by
  simp [path,ray,add_smul,mul_smul]

theorem StokesStream.plate_strict (p : StokesStream u v a h c) (hr : 0 < r)
    (hlt : r < R) (hw : c = 0 ∨ R < c) : v (r,0) < v (R,0) := by
  apply (Plate.weak p hr hlt.le hw).lt_of_ne
  intro he
  let t := (r+R)/2
  have ht : t ∈ Ioo r R := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  have ht₀ := hr.trans ht.1
  have ht₁ := p.plate ht₀ (inside_left ht.2.le hw)
  obtain ⟨q,e⟩ := p.axis
  have hi := embed_inside ht₁
  have hp := embed_nonzero ht₁.1
  have hg : reg a h c (embed (t,0)) := ⟨hi, fun j => hp j.1⟩
  have hc : Tendsto (fun d : ℝ => t+d*t) (𝓝 0) (𝓝 t) := by
    have hcont : Continuous (fun d : ℝ => t+d*t) := by fun_prop
    simpa only [zero_mul,add_zero] using hcont.continuousAt (x := 0) |>.tendsto
  have hj : Jet (rayStream (liftQ q) 0 (embed (t,0))) 0 0 := by
    apply (Jet.const (v (r,0))).congr
    filter_upwards [hc.eventually (isOpen_Ioo.eventually_mem ht)] with d hd
    have hlow := hr.trans hd.1
    have hy := Plate.weak p hr hd.1.le (inside_left hd.2.le hw)
    have hz := Plate.weak p hlow hd.2.le hw
    have hval : v (r,0) = v (t+d*t,0) := le_antisymm hy (hz.trans he.ge)
    rw [rayStream,ray_plate]
    exact hval.trans (e.restrict (p := (t+d*t,0)) hlow).self_of_nhds
  have hc' := p.current e
  exact (lt_irrefl (0:ℝ)) (strict_curvature _ a h c hc'.profile hc'.smooth _ hg hp 0 0 hj)

theorem StokesStream.unique_exit (p : StokesStream u v a h c) (hs : 0 < s) (ht : s < 2) :
    ∃ R : ℝ, 0 < R ∧ (c = 0 ∨ R < c) ∧ v (R,0) = s ∧
      (∀ r : ℝ, 0 < r → (c = 0 ∨ r < c) → (v (r,0) = s ↔ r = R)) := by
  obtain ⟨T,ht₀,hw,hb⟩ := p.above_target ht
  have hcont : ContinuousOn (plateValue v) (Icc 0 T) := p.plate_cont.mono Icc_subset_Ici_self
  have hn : s ∈ Icc (plateValue v 0) (plateValue v T) := by
    rw [plate_zero,plate_eq v ht₀]
    exact ⟨hs.le,hb.le⟩
  obtain ⟨R,hR,he⟩ := intermediate_value_Icc ht₀.le hcont hn
  have h₁ : 0 < R := by
    apply hR.1.lt_of_ne
    intro h0
    subst R
    rw [plate_zero] at he
    exact hs.ne he
  rw [plate_eq v h₁] at he
  have h₂ : R < T := by
    apply hR.2.lt_of_ne
    intro h0
    subst R
    exact hb.ne he.symm
  have hy : c = 0 ∨ R < c := hw.imp_right (lt_of_lt_of_le h₂)
  refine ⟨R,h₁,hy,he,fun r hr hrw => ⟨fun hle => ?_,fun eq => eq ▸ he⟩⟩
  rcases lt_trichotomy r R with hl|hl|hl
  · exact ((p.plate_strict hr hl hy).ne (hle.trans he.symm)).elim
  · exact hl
  · exact ((p.plate_strict h₁ hl hrw).ne (he.trans hle.symm)).elim

end Nobili
