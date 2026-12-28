module

public import NobiliProofs.Nobili.Wall

@[expose] public section

/-!
# Weak minimum principle with no boundary hypothesis on the axis

A bounded-below harmonic function is nonnegative in a punctured cylinder
if it is nonnegative on the faces. Neither compactness of the cylinder nor
a value for the function on the puncture is required.
-/

open Filter Topology Set
noncomputable section
namespace Nobili

variable {F : E → ℝ} {P : E} {h c k ε l : ℝ}

theorem Trace.minimum (ht : Trace F P l) (hf : IsLocalMin F P) : 0 ≤ l := by
  obtain ⟨b,d,hj,rfl⟩ := ht
  apply Finset.sum_nonneg
  intro i _
  have hv : ∀ᶠ t in 𝓝 (0:ℝ), F P ≤ F (line P i t) := by
    have hc : Tendsto (line P i) (𝓝 0) (𝓝 P) := by
      simpa using (line_cont P i).continuousAt (x := 0) |>.tendsto
    exact hc.eventually hf
  exact ((Jet.const (F P)).touch (hj i) (by simp) hv).2

private def band (h k ε : ℝ) : Set E :=
  {P | |P.2| ≤ h ∧ ε ≤ k * ‖P.1‖ ^ 2 ∧ ε * ‖P.1‖ ^ 2 ≤ k}

private theorem compact_band (h k : ℝ) (he : 0 < ε) : IsCompact (band h k ε) := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨?_,?_⟩
  · have h₁ : Continuous (fun P : E => |P.2|) := by fun_prop
    have h₂ : Continuous (fun P : E => k * ‖P.1‖^2) := by fun_prop
    have h₃ : Continuous (fun P : E => ε * ‖P.1‖^2) := by fun_prop
    exact (isClosed_le h₁ continuous_const).inter
      ((isClosed_le continuous_const h₂).inter (isClosed_le h₃ continuous_const))
  · apply (Metric.isBounded_iff_subset_closedBall (0 : E)).mpr
    refine ⟨max (k/ε+1) h, ?_⟩
    intro X hx
    have hr : ‖X.1‖^2 ≤ k/ε := (le_div_iff₀ he).mpr (by rw [mul_comm]; exact hx.2.2)
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
    exact max_le_max (by nlinarith [sq_nonneg (‖X.1‖-1)]) hx.1

private theorem band_ne (hx : P ∈ band h k ε) (he : 0 < ε) : P.1 ≠ 0 := by
  intro hz
  have hl := hx.2.1
  simp [hz] at hl
  exact he.not_ge hl

private theorem forced_band (he : 0 < ε) (hp : P.1 ≠ 0)
    (hz : |P.2| ≤ h) (hl : -k ≤ F P) (hm : F P + ε * radialWall h P < 0) :
    P ∈ band h k ε := by
  have hu := sq_pos_of_pos (norm_pos_iff.mpr hp)
  have hb : ‖P.1‖^2 + 1 / ‖P.1‖^2 ≤ radialWall h P := by
    unfold radialWall
    linarith [sq_le_sq.mpr (hz.trans (le_abs_self _))]
  have h₁ := mul_le_mul_of_nonneg_left hb he.le
  have h₂ := div_pos one_pos hu
  have ha : ε * (1 / ‖P.1‖^2) ≤ k := by linarith [mul_pos he hu]
  rw [← mul_div_assoc,mul_one,div_le_iff₀ hu] at ha
  exact ⟨hz,ha,by linarith [mul_pos he h₂]⟩

private theorem positive_wall (hP : |P.2| ≤ h) : 0 < radialWall h P := by
  unfold radialWall
  have hx : 0 ≤ 1 / ‖P.1‖^2 := by positivity
  linarith [sq_le_sq.mpr (hP.trans (le_abs_self _)),sq_nonneg ‖P.1‖]

theorem punctured_minimum
    (hc : ∀ X : E, X.1 ≠ 0 → ContinuousAt F X)
    (hb : ∀ X : E, X.1 ≠ 0 → ¬innerCyl h c X → 0 ≤ F X)
    (hl : ∀ X : E, X.1 ≠ 0 → innerCyl h c X → -k ≤ F X)
    (ht : ∀ X : E, X.1 ≠ 0 → innerCyl h c X → Trace F X 0)
    (hp : P.1 ≠ 0) (hr : innerCyl h c P) : 0 ≤ F P := by
  have suffices_small : ∀ ε : ℝ, 0 < ε → 0 ≤ F P + ε * radialWall h P := by
    intro ε he
    let G (X : E) := F X + ε * radialWall h X
    by_contra! hbad
    have ha : P ∈ band h k ε := forced_band he hp hr.1.le (hl P hp hr) hbad
    have hcont : ContinuousOn G (band h k ε) := by
      intro Y hy
      have hn := band_ne hy he
      have hne := (sq_pos_of_pos (norm_pos_iff.mpr hn)).ne'
      have hw : ContinuousAt (radialWall h) Y := by
        unfold radialWall
        fun_prop (disch := assumption)
      exact ((hc _ hn).add (continuousAt_const.mul hw)).continuousWithinAt
    obtain ⟨Q,hq,hmin⟩ := (compact_band h k he).exists_isMinOn ⟨P,ha⟩ hcont
    have hn := band_ne hq he
    have hneg : G Q < 0 := (hmin ha).trans_lt hbad
    have hreg : innerCyl h c Q := by
      by_contra hu
      exact hneg.not_ge (add_nonneg (hb Q hn hu) (mul_pos he (positive_wall hq.1)).le)
    have hm : IsLocalMin G Q := by
      filter_upwards [(inner_open h c).eventually_mem hreg,
        continuous_fst.continuousAt.eventually_ne hn] with Y hy hy'
      rcases lt_or_ge (G Y) 0 with h₁ | h₁
      · exact hmin (forced_band he hy' hy.1.le (hl _ hy' hy) h₁)
      · exact hneg.le.trans h₁
    have tr : Trace G Q (0 + ε * (-2)) := (ht _ hn hreg).add ((trace_radialWall hn h).scale ε)
    linarith [tr.minimum hm]
  have hh : Continuous (fun ε : ℝ => F P + ε * radialWall h P) := by fun_prop
  have he : Tendsto (fun ε : ℝ => F P + ε * radialWall h P) (𝓝[>] 0) (𝓝 (F P)) := by
    simpa using (hh.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply ge_of_tendsto he
  filter_upwards [self_mem_nhdsWithin] with ε hε using suffices_small ε hε

end Nobili
