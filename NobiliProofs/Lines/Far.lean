module

public import NobiliProofs.Lines.Unique

@[expose] public section

/-!
# A bound far from the axis

A translated quadratic on the cylinder |x-y| ≤ |y|/2, |z| ≤ h
bounds H(y,0) by 16(1+5h²)/|y|⁴. This suffices to locate the exit
of every streamline in the infinite slab.
-/

open Filter Topology Set
noncomputable section
namespace Nobili
namespace Far

variable {u v : M → ℝ} {U H : E → ℝ} {a h c r s : ℝ}
  {P : E} {y : X}

def shield (h : ℝ) (y : X) (P : E) : ℝ :=
  1 + 5 * h^2 - 5 * P.2^2 + ‖P.1 - y‖^2

theorem trace_shift (P : E) (y : X) : Trace (fun Q => ‖Q.1 - y‖^2) P 8 := by
  obtain ⟨b,d,hj,hc⟩ := trace_radius (P - (y,0))
  refine ⟨b,d,fun i => ?_,hc⟩
  apply (hj i).congr
  filter_upwards with t
  change ‖P.1 - y + t • (unit i).1‖^2 = ‖P.1 + t • (unit i).1 - y‖^2
  rw [sub_add_eq_add_sub]

theorem trace_shield (hp : P.1 ≠ 0) (h : ℝ) (y : X) :
    Trace (shield h y) P (-2) := by
  have ht := (((trace_radialWall hp h).add ((trace_inverse hp).scale (-1))).add
      ((trace_radius P).scale (-1))).add (trace_shift P y)
  have he : shield h y = fun Q => ((radialWall h Q +
      -1 * (1 / ‖Q.1‖^2)) + -1 * ‖Q.1‖^2) + ‖Q.1 - y‖^2 := by
    funext Q
    unfold shield radialWall
    ring
  rw [he]
  convert ht using 1
  norm_num

def tube (h : ℝ) (y : X) : Set E := Metric.closedBall y (‖y‖/2) ×ˢ Icc (-h) h

theorem compact (h : ℝ) (y : X) : IsCompact (tube h y) :=
  (isCompact_closedBall _ _).prod isCompact_Icc

theorem bound (ht : P ∈ tube h y) : ‖y‖/2 ≤ ‖P.1‖ := by
  have hd : ‖P.1 - y‖ ≤ ‖y‖/2 := by
    rw [← dist_eq_norm]
    exact Metric.mem_closedBall.mp ht.1
  have hn := norm_sub_norm_le y P.1
  rw [norm_sub_rev] at hn
  linarith only [hn,hd]

theorem off (ht : P ∈ tube h y) (hy : y ≠ 0) : P.1 ≠ 0 :=
  norm_pos_iff.mp ((half_pos (norm_pos_iff.mpr hy)).trans_le (bound ht))

theorem shield_bound (ht : P ∈ tube h y) :
    ‖P.1-y‖^2 ≤ shield h y P := by
  have hz : |P.2| ≤ h := abs_le.mpr ht.2
  have hs := sq_le_sq.mpr (hz.trans (le_abs_self h))
  unfold shield
  linarith only [hs]

theorem far_estimate (p : Profile H a h c) (hy : y ≠ 0) :
    ‖y‖ ^ 4 * H (y,0) ≤ 16 * (1+5*h^2) := by
  have hr := norm_pos_iff.mpr hy
  have hh := p.height.trans_le p.top
  let G := fun P => 16 * shield h y P + (-‖y‖^4) * H P
  have hcont : ContinuousOn G (tube h y) := by
    intro Q hQ
    have hs : ContinuousAt (shield h y) Q := by unfold shield; fun_prop
    have hc := p.cont Q (fun j => off hQ hy j.1)
    exact ((continuousAt_const.mul hs).add (continuousAt_const.mul hc)).continuousWithinAt
  have h0 : (y,(0:ℝ)) ∈ tube h y :=
    ⟨Metric.mem_closedBall_self (half_pos hr).le,neg_nonpos.mpr hh.le,hh.le⟩
  obtain ⟨Q,hQ,hm⟩ := (compact h y).exists_isMinOn ⟨_,h0⟩ hcont
  have hn := off hQ hy
  by_contra! hbad
  have hneg : G Q < 0 := by
    apply (hm h0).trans_lt
    simp only [G,shield,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,add_zero]
    linarith only [hbad]
  have hpen : 16 * ‖Q.1-y‖^2 ≤ 16 * shield h y Q :=
    mul_le_mul_of_nonneg_left (shield_bound hQ) (by norm_num)
  have hi : innerCyl h c Q := by
    by_contra hc
    have ht := p.outer Q hc (fun j => hn j.1)
    dsimp only [G] at hneg
    rw [ht,mul_zero,add_zero] at hneg
    exact hneg.not_ge ((by positivity : 0 ≤ 16 * ‖Q.1-y‖^2).trans hpen)
  have hreg : reg a h c Q := ⟨hi,fun j => hn j.1⟩
  have hmj : ‖y‖^2 * H Q ≤ 4 := by
    have hsq := pow_le_pow_left₀ (half_pos hr).le (bound hQ) 2
    have hmul := mul_le_mul_of_nonneg_right hsq (p.pos Q hreg).le
    linarith only [hmul,p.majorant Q hreg]
  have hx : dist Q.1 y < ‖y‖/2 := by
    rw [dist_eq_norm]
    by_contra! hu
    have ht := pow_le_pow_left₀ (half_pos hr).le hu 2
    have hu' := mul_le_mul_of_nonneg_left hmj (sq_nonneg ‖y‖)
    dsimp only [G] at hneg
    linarith only [hu',ht,hpen,hneg]
  have hlocal : IsLocalMin G Q := by
    have hh₁ : ∀ᶠ R : E in 𝓝 Q, R.1 ∈ Metric.closedBall y (‖y‖/2) :=
      continuous_fst.continuousAt.eventually (Metric.closedBall_mem_nhds_of_mem hx)
    have hh₂ : ∀ᶠ R : E in 𝓝 Q, R.2 ∈ Icc (-h) h :=
      continuous_snd.continuousAt.eventually
        (Icc_mem_nhds (abs_lt.mp hi.1).1 (abs_lt.mp hi.1).2)
    filter_upwards [hh₁,hh₂] with R hr₁ hr₂ using hm (show R ∈ tube h y from ⟨hr₁,hr₂⟩)
  have tr : Trace G Q (16*(-2) + (-‖y‖^4)*0) :=
    ((trace_shield hn h y).scale 16).add ((p.harmonic Q hreg).scale _)
  have impossible := tr.minimum hlocal
  norm_num at impossible

end Far

variable {a h c r s : ℝ} {u v : M → ℝ}

theorem StokesStream.plate_decay (p : StokesStream u v a h c) (hr : 0 < r) :
    r ^ 2 * (2 - v (r,0)) ≤ 32 * (1+5*h^2) := by
  obtain ⟨q,e⟩ := p.axis
  have hn := embed_nonzero (p := (r,0)) hr
  have hb := Far.far_estimate (p.current e).profile hn
  change ‖(embed (r,0)).1‖^4 * liftQ q (embed (r,0)) ≤ _ at hb
  have he : ‖(embed (r,0)).1‖ = r := embed_radius hr
  rw [he] at hb
  rw [(e.restrict (p := (r,0)) hr).self_of_nhds,Function.comp_apply,stream,he]
  linarith only [hb]

theorem StokesStream.above_target (p : StokesStream u v a h c) (ht : s < 2) :
    ∃ R : ℝ, 0 < R ∧ (c = 0 ∨ R ≤ c) ∧ s < v (R,0) := by
  rcases p.wall.eq_or_lt with hc|hc
  · let b := 32 * (1+5*h^2) / (2-s)
    let t := Real.sqrt b
    have he := sub_pos.mpr ht
    have hb : 0 ≤ b := by unfold b; positivity
    have hq : t^2 = b := Real.sq_sqrt hb
    have hl : t^2 < (t+1)^2 := by nlinarith [show 0 ≤ t from Real.sqrt_nonneg _]
    have hr : 0 < t+1 := by unfold t; positivity
    refine ⟨t+1,hr,Or.inl hc.symm,?_⟩
    have h₂ : 32 * (1+5*h^2) < (t+1)^2 * (2-s) := by
      apply (div_lt_iff₀ he).mp
      exact hq.symm.trans_lt hl
    have h₃ := (p.plate_decay hr).trans_lt h₂
    have h₄ := lt_of_mul_lt_mul_left h₃ (sq_nonneg _)
    linarith only [h₄]
  · refine ⟨c,hc,Or.inr le_rfl,?_⟩
    rw [p.outer (c,0) hc (fun q => q.2.2.elim hc.ne' (lt_irrefl c))]
    exact ht

end Nobili
