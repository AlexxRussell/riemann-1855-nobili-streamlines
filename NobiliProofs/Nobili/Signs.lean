module

public import NobiliProofs.Nobili.Minimum
public import NobiliProofs.Nobili.Strong
public import NobiliProofs.Nobili.Stokes
public import NobiliProofs.Nobili.Remainder

@[expose] public section

/-!
# The bounds on the lifted stream

The same minimum principle controls both signs. For strict positivity,
a zero anywhere in the regular set would propagate down an open radial
segment toward the origin, in conflict with the regular source remainder.
-/

open Filter Topology Set
noncomputable section
namespace Nobili

variable {U H : E → ℝ} {a h c : ℝ} {P : E}

private theorem exists_transverse {s : E → Prop} (hs : ∀ᶠ Q in 𝓝 P, s Q) :
    ∃ Q, s Q ∧ Q.1 ≠ 0 := by
  by_cases hp : P.1 = 0
  · let R := line P (some 0)
    have hr : Tendsto R (𝓝[>] 0) (𝓝 P) := by
      have he : R 0 = P := by simp [R]
      exact he ▸ (line_cont P (some 0)).continuousAt.continuousWithinAt
    obtain ⟨t,ht,ht'⟩ := ((hr.eventually hs).and self_mem_nhdsWithin).exists
    refine ⟨R t,ht,?_⟩
    have hn : t ≠ 0 := (show 0 < t from ht').ne'
    intro hx
    have he := congrArg (fun x : X => x 0) hx
    simp [R,line,unit,hp,hn] at he
  · exact ⟨P,hs.self_of_nhds,hp⟩

theorem Current.bounds (p : Current U H a h c) (hr : innerCyl h c P) (hp : P.1 ≠ 0) :
    0 ≤ H P ∧ H P ≤ 1 / ‖P.1‖^2 := by
  obtain ⟨k,_,hl⟩ := p.coarse
  constructor
  · exact punctured_minimum (k := k)
      (fun X hx => p.cont X (fun q => hx q.1))
      (fun X hx hi => (p.outer X hi (fun q => hx q.1)).ge)
      (fun X hx hi => (hl X hi hx).1)
      (fun X hx hi => p.harmonic X ⟨hi,fun q => hx q.1⟩) hp hr
  · rw [← sub_nonneg]
    apply punctured_minimum (k := k) _ _ (fun X hx hi => (hl X hi hx).2) _ hp hr
    · intro X hx
      have hu := (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne'
      exact (continuousAt_const.div (continuous_fst.continuousAt.norm.pow 2) hu).sub
        (p.cont X (fun q => hx q.1))
    · intro X hx hi
      rw [p.outer X hi (fun q => hx q.1),sub_zero]
      positivity
    · intro X hx hi
      have ht := (trace_inverse hx).add ((p.harmonic X ⟨hi,fun q => hx q.1⟩).scale (-1))
      simpa only [neg_one_mul,sub_eq_add_neg,mul_zero,add_zero,neg_zero] using ht

theorem Current.nonnegative (p : Current U H a h c) (hr : reg a h c P) : 0 ≤ H P := by
  by_contra! hn
  obtain ⟨Q,⟨hi,hq⟩,hx⟩ := exists_transverse
    (((inner_open h c).eventually_mem hr.1).and
      ((p.cont P hr.2).eventually (gt_mem_nhds hn)))
  exact hq.not_ge (p.bounds hi hx).1

theorem Current.near_zero (p : Current U H a h c) (hr : reg a h c P) (hz : H P = 0) :
    ∀ᶠ Q in 𝓝 P, H Q = 0 := by
  apply trace_strong_min (K := 0) _ hz
  filter_upwards [(reg_open a h c).eventually_mem hr] with Q hq
  exact ⟨p.cont Q hq.2,p.nonnegative hq,0,p.harmonic Q hq,by simp⟩

private theorem pole_at_zero (ha : 0 < a) (h : ℝ) :
    ContinuousAt (poleStream a h) 0 ∧ poleStream a h 0 = 0 := by
  have hu : Real.sqrt (‖(0 : E).1‖^2 + (|(0 : E).2| - a)^2) = a := by
    simp [Real.sqrt_sq ha.le]
  constructor
  · unfold poleStream
    have hn := hu.trans_ne ha.ne'
    exact continuousAt_const.mul (continuousAt_const.add
      ((continuous_snd.continuousAt.abs.sub continuousAt_const).div
        (((continuous_fst.continuousAt.norm.pow 2).add
          ((continuous_snd.continuousAt.abs.sub continuousAt_const).pow 2)).sqrt) hn))
  · unfold poleStream
    rw [hu]
    simp [ha.ne']

private theorem radial_regular (hr : innerCyl h c P) (hp : P.1 ≠ 0)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : reg a h c (t • P) := by
  have ht' : ‖t‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_pos ht.1]; exact ht.2
  refine ⟨⟨?_,?_⟩,fun q => smul_ne_zero ht.1.ne' hp q.1⟩
  · rw [Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt hr.1
  · refine hr.2.imp_right (fun hbound => ?_)
    rw [Prod.smul_fst,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans_lt hbound

private theorem radial_zeros (p : Current U H a h c) (hr : innerCyl h c P)
    (hp : P.1 ≠ 0) (hz : H P = 0) : ∀ t ∈ Ioc (0:ℝ) 1, H (t • P) = 0 := by
  let R := fun t : ℝ => t • P
  let A := {Q : E | reg a h c Q ∧ H Q = 0}
  let B := {Q : E | reg a h c Q ∧ H Q ≠ 0}
  have hc : Continuous R := continuous_id.smul continuous_const
  have ha : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro Q hq
    exact ((reg_open a h c).eventually_mem hq.1).and (p.near_zero hq.1 hq.2)
  have hb : IsOpen B := by
    apply isOpen_iff_mem_nhds.mpr
    intro Q hq
    exact ((reg_open a h c).eventually_mem hq.1).and ((p.cont Q hq.1.2).eventually_ne hq.2)
  have hd : Disjoint (R ⁻¹' A) (R ⁻¹' B) :=
    disjoint_left.mpr fun _ hx hy => hy.2 hx.2
  have hsub : Ioc (0:ℝ) 1 ⊆ R ⁻¹' A ∪ R ⁻¹' B := by
    intro t ht
    have h := radial_regular (a := a) hr hp ht
    by_cases hz' : H (R t) = 0
    · exact Or.inl ⟨h,hz'⟩
    · exact Or.inr ⟨h,hz'⟩
  have hm : 1 ∈ R ⁻¹' A := by
    change reg a h c ((1:ℝ) • P) ∧ H ((1:ℝ) • P) = 0
    rw [one_smul]
    exact ⟨⟨hr,fun q => hp q.1⟩,hz⟩
  have hall : Ioc (0:ℝ) 1 ⊆ R ⁻¹' A := isPreconnected_Ioc.subset_left_of_subset_union
    (ha.preimage hc) (hb.preimage hc) hd hsub ⟨1,⟨zero_lt_one,le_rfl⟩,hm⟩
  exact fun _ ht => (hall ht).2

theorem Current.positive (p : Current U H a h c) (hr : reg a h c P) : 0 < H P := by
  apply lt_of_le_of_ne (p.nonnegative hr)
  intro hz
  obtain ⟨Q,⟨hq,he⟩,hx⟩ := exists_transverse
    (((inner_open h c).eventually_mem hr.1).and (p.near_zero hr hz.symm))
  obtain ⟨C,_,hc⟩ := p.remainder
  have hm : ∀ᶠ X in 𝓝 (0 : E), C * ‖X.1‖^2 < 2 - poleStream a h X := by
    obtain ⟨hp,hp'⟩ := pole_at_zero p.height h
    exact (continuousAt_const.mul (continuous_fst.continuousAt.norm.pow 2)).eventually_lt
      (continuousAt_const.sub hp) (by simp [hp'])
  have ht : Tendsto (fun t : ℝ => t • Q) (𝓝[>] 0) (𝓝 0) := by
    have hc' : Continuous (fun t : ℝ => t • Q) := by fun_prop
    simpa only [zero_smul] using (hc'.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  obtain ⟨t,ht',ht''⟩ := ((ht.eventually hm).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hi : t ∈ Ioc (0:ℝ) 1 := ⟨ht''.1,ht''.2.le⟩
  have htq := hc (t • Q) (radial_regular (a := a) hq hx hi).1 (smul_ne_zero hi.1.ne' hx)
  rw [stream,radial_zeros p hq hx he t hi,mul_zero,sub_zero] at htq
  exact ht'.not_ge ((le_abs_self _).trans htq)

theorem Current.profile (p : Current U H a h c) : Profile H a h c where
  height := p.height
  top := p.top
  wall := p.wall
  cont := p.cont
  pos := fun _ => p.positive
  outer := p.outer
  harmonic := p.harmonic
  majorant := by
    intro P hp
    by_cases h : P.1 = 0
    · simp [h]
    rw [mul_comm]
    exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr h))).mp (p.bounds hp.1 h).2
  growth := p.growth

end Nobili
