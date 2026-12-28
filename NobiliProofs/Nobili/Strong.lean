module

public import NobiliProofs.Nobili.Base
public import NobiliProofs.Nobili.Jets

@[expose] public section

/-! A local strong minimum principle using only the five coordinate jets. -/

open Filter Topology
noncomputable section
namespace Nobili
namespace StrongAux

variable {P Q Y : E} {u K η : ℝ} {f g : E → ℝ}

/-- The square of the Euclidean distance, in the product norm topology on E. -/
def s (Y Q : E) : ℝ := ‖Q.1 - Y.1‖ ^ 2 + (Q.2 - Y.2) ^ 2

theorem s_cont (Y : E) : Continuous (s Y) := by
  unfold s
  fun_prop

theorem s_self (Y : E) : s Y Y = 0 := by simp [s]

theorem dist_sq_le (Y Q : E) : dist Q Y ^ 2 ≤ s Y Q := by
  rw [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  unfold s
  rcases le_total ‖Q.1 - Y.1‖ |Q.2 - Y.2| with h | h
  · rw [max_eq_right h, sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (sq_nonneg _)

theorem s_nonneg (Y Q : E) : 0 ≤ s Y Q :=
  (sq_nonneg _).trans (dist_sq_le Y Q)

def component (Y Q : E) : Axis → ℝ
  | none => Q.2 - Y.2
  | some i => (Q.1 - Y.1) i

theorem sum_sq (Y Q : E) : ∑ i, component Y Q i ^ 2 = s Y Q := by
  rw [Fintype.sum_option, s, EuclideanSpace.real_norm_sq_eq]
  exact add_comm _ _

theorem s_line (Y Q : E) (i : Axis) (t : ℝ) :
    s Y (line Q i t) = s Y Q + 2 * component Y Q i * t + t ^ 2 := by
  cases i with
  | none =>
    change ‖Q.1 + t • (0 : X) - Y.1‖ ^ 2 + (Q.2 + t • (1 : ℝ) - Y.2) ^ 2 = _
    simp only [smul_zero, add_zero, smul_eq_mul, mul_one, component, s]
    ring
  | some i =>
    change ‖Q.1 + t • EuclideanSpace.single i (1 : ℝ) - Y.1‖ ^ 2 +
      (Q.2 + t • (0 : ℝ) - Y.2) ^ 2 = _
    rw [add_sub_right_comm, norm_add_sq_real, real_inner_smul_right,
      EuclideanSpace.inner_single_right, norm_smul]
    simp [component, s, Real.norm_eq_abs, sq_abs]
    ring

/-- A coordinatewise comparison at a local minimum of the difference.
The contact value need not be zero. -/
theorem trace_compare {l m : ℝ} (hf : Trace f Q l) (hg : Trace g Q m)
    (hm : ∀ᶠ R in 𝓝 Q, f Q - g Q ≤ f R - g R) : m ≤ l := by
  obtain ⟨b, c, h, rfl⟩ := hf
  obtain ⟨d, e, k, rfl⟩ := hg
  apply Finset.sum_le_sum
  intro i _
  have ht : Tendsto (line Q i) (𝓝 0) (𝓝 Q) := by
    simpa only [line_zero] using (line_cont Q i).tendsto 0
  have he : g (line Q i 0) + (f Q - g Q) = f (line Q i 0) := by
    rw [line_zero]
    ring
  have hle : ∀ᶠ t in 𝓝 0, g (line Q i t) + (f Q - g Q) ≤ f (line Q i t) := by
    filter_upwards [ht.eventually hm] with t hmin
    exact (le_sub_iff_add_le'.mp hmin)
  simpa only [add_zero] using
    (((k i).add (Jet.const (f Q - g Q))).touch (h i) he hle).2

/-- The polynomial barrier multiplied by the positive squared radius u. -/
def B (Y : E) (u : ℝ) (Q : E) : ℝ :=
  u * (u - s Y Q) + 4 * (u - s Y Q) ^ 2

theorem B_cont (Y : E) (u : ℝ) : Continuous (B Y u) := by
  unfold B
  exact (continuous_const.mul (continuous_const.sub (s_cont Y))).add
    (continuous_const.mul ((continuous_const.sub (s_cont Y)).pow 2))

theorem jet_sq {v : ℝ → ℝ} {a b : ℝ} (h : Jet v a b) :
    Jet (fun t => v t ^ 2) (2 * v 0 * a) (2 * (a ^ 2 + v 0 * b)) := by
  obtain ⟨w, hw, rfl, dw⟩ := h
  refine ⟨fun t => 2 * v t * w t, ?_, rfl, ?_⟩
  · filter_upwards [hw] with t ht
    simpa using ht.fun_pow 2
  · refine ((hw.self_of_nhds.const_mul 2).mul dw).congr_deriv ?_
    ring

theorem jet_gap (Y Q : E) (u : ℝ) (i : Axis) :
    Jet (fun t => u - s Y (line Q i t)) (-2 * component Y Q i) (-2) := by
  simp only [s_line]
  refine ⟨fun t => -2 * component Y Q i + -2 * t,
    Eventually.of_forall fun t => ?_, by ring, ?_⟩
  · have hd := hasDerivAt_id' t
    refine ((((hd.const_mul (2 * component Y Q i)).const_add (s Y Q)).add
      (hd.fun_pow 2)).const_sub u).congr_deriv ?_
    ring
  · exact (hasDerivAt_const_mul (-2 : ℝ)).const_add _

theorem trace_B (Y Q : E) (u η : ℝ) :
    Trace (fun R => η * B Y u R) Q (η * (112 * s Y Q - 90 * u)) := by
  let d (i : Axis) := -2 * component Y Q i
  let e (i : Axis) := 32 * component Y Q i ^ 2 + (-2 * u - 16 * (u - s Y Q))
  refine ⟨fun i => η * (u * d i + 4 * (2 * (u - s Y Q) * d i)),
    fun i => η * e i, ?_, ?_⟩
  · intro i
    have h := jet_gap Y Q u i
    have hB := ((h.scale u).add ((jet_sq h).scale 4)).scale η
    rw [line_zero] at hB
    have he : e i = u * (-2) + 4 * (2 * ((-2 * component Y Q i) ^ 2 +
        (u - s Y Q) * (-2))) := by
      unfold e
      ring
    rw [← he] at hB
    exact hB
  · unfold e
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      show Fintype.card Axis = 5 by simp [Axis]]
    ring

theorem B_upper (hu : 0 < u) (hq : s Y Q ≤ u) : B Y u Q ≤ 5 * u ^ 2 := by
  have h := sub_le_self u (s_nonneg Y Q)
  unfold B
  linarith only [mul_le_mul_of_nonneg_left h hu.le, (sq_le_sq₀ (sub_nonneg.mpr hq) hu.le).2 h]

theorem B_outside (hlo : u ≤ s Y Q) (hhi : s Y Q < 5 * u / 4) : B Y u Q ≤ 0 := by
  rw [show B Y u Q = (u - s Y Q) * (5 * u - 4 * s Y Q) by unfold B; ring]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlo) (by linarith only [hhi])

theorem strict_trace (hu : 0 < u) (hk : |K| * u ≤ 1) (hη : 0 < η)
    (hlo : 9 * u / 10 < s Y Q) (hhi : s Y Q ≤ u) (hf : 0 ≤ f Q)
    (hval : f Q - η * B Y u Q ≤ 0) :
    K * f Q < η * (112 * s Y Q - 90 * u) := by
  have hbound := (sub_nonpos.mp hval).trans (mul_le_mul_of_nonneg_left (B_upper hu hhi) hη.le)
  calc
    K * f Q ≤ |K| * (η * (5 * u ^ 2)) := mul_le_mul (le_abs_self K) hbound hf (abs_nonneg K)
    _ = η * (5 * u) * (|K| * u) := by ring
    _ ≤ η * (5 * u) := mul_le_of_le_one_right (by positivity) hk
    _ < η * (112 * s Y Q - 90 * u) := mul_lt_mul_of_pos_left (by linarith only [hu, hlo]) hη

theorem sublevel_compact (Y : E) (u : ℝ) : IsCompact {Q | s Y Q ≤ u} := by
  refine (isCompact_closedBall Y (Real.sqrt u)).of_isClosed_subset
    (isClosed_le (s_cont Y) continuous_const) ?_
  intro Q hQ
  exact Metric.mem_closedBall.mpr (Real.le_sqrt_of_sq_le ((dist_sq_le Y Q).trans hQ))

/-- Strict separation on the inner ball leaves only the shell as a possible
location of a nonpositive minimum. -/
theorem choose_scale (hu : 0 < u) (hc : ContinuousOn f {Q | s Y Q ≤ u})
    (hp : ∀ Q, s Y Q < u → 0 < f Q) :
    ∃ η > 0, ∀ Q, s Y Q ≤ 9 * u / 10 → 0 < f Q - η * B Y u Q := by
  have hlt : 9 * u / 10 < u := by linarith
  have hsub : {Q | s Y Q ≤ 9 * u / 10} ⊆ {Q | s Y Q ≤ u} :=
    fun _ h => le_trans h hlt.le
  obtain ⟨a, ha, hmin⟩ := (sublevel_compact Y (9 * u / 10)).exists_forall_le'
    (hc.mono hsub) (fun Q hQ => hp Q (lt_of_le_of_lt hQ hlt))
  have hd : 0 < 5 * u ^ 2 := by positivity
  obtain ⟨η, hη, hηa⟩ := exists_between (div_pos ha hd)
  refine ⟨η, hη, fun Q hQ => sub_pos.mpr ?_⟩
  calc
    η * B Y u Q ≤ η * (5 * u ^ 2) := mul_le_mul_of_nonneg_left (B_upper hu (hQ.trans hlt.le)) hη.le
    _ < a := (lt_div_iff₀ hd).mp hηa
    _ ≤ f Q := hmin Q hQ

/-- Choosing Y near P puts the entire closed Euclidean ball through P in
the prescribed neighborhood, including a further neighborhood of each point. -/
theorem localize {p : E → Prop} (h : ∀ᶠ Q in 𝓝 P, p Q) (K : ℝ) :
    ∀ᶠ Y in 𝓝 P, |K| * s Y P ≤ 1 ∧ ∀ Q, s Y Q ≤ s Y P → ∀ᶠ R in 𝓝 Q, p R := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp h.eventually_nhds
  have hc : Continuous (fun Y : E => s Y P) := by unfold s; fun_prop
  have ht : Tendsto (fun Y => s Y P) (𝓝 P) (𝓝 0) := by
    simpa only [s_self] using hc.tendsto P
  have hk : Tendsto (fun Y => |K| * s Y P) (𝓝 P) (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul |K|
  have hr2 : 0 < (r / 2) ^ 2 := by positivity
  filter_upwards [hk.eventually (eventually_lt_nhds zero_lt_one),
    ht.eventually (eventually_lt_nhds hr2)] with Y hK hY
  refine ⟨hK.le, fun Q hQ => hb ?_⟩
  have h1 := (sq_lt_sq₀ dist_nonneg (half_pos hr).le).mp ((dist_sq_le Y P).trans_lt hY)
  have h2 := (sq_lt_sq₀ dist_nonneg (half_pos hr).le).mp
    ((dist_sq_le Y Q).trans_lt (lt_of_le_of_lt hQ hY))
  rw [dist_comm P Y] at h1
  exact (dist_triangle Q Y P).trans_lt (by linarith only [h1, h2])

theorem nearest_zero (hc : ContinuousOn f {Q | s Y Q ≤ s Y P}) (hz : f P = 0)
    (hy : f Y ≠ 0) : ∃ Z, f Z = 0 ∧ 0 < s Y Z ∧ s Y Z ≤ s Y P ∧
      ∀ Q, s Y Q < s Y Z → f Q ≠ 0 := by
  have hD := sublevel_compact Y (s Y P)
  have hzset : IsCompact ({Q | s Y Q ≤ s Y P} ∩ f ⁻¹' {0}) :=
    hD.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hD.isClosed isClosed_singleton)
      Set.inter_subset_left
  have hP : P ∈ {Q | s Y Q ≤ s Y P} ∩ f ⁻¹' {0} := by
    exact ⟨show s Y P ≤ s Y P from le_rfl, hz⟩
  obtain ⟨Z, hZ, hm⟩ := hzset.exists_isMinOn ⟨P, hP⟩ (s_cont Y).continuousOn
  have hz' : f Z = 0 := hZ.2
  have hne : Z ≠ Y := by
    intro he
    exact hy (he ▸ hz')
  refine ⟨Z, hz', lt_of_lt_of_le (pow_pos (dist_pos.mpr hne) 2) (dist_sq_le Y Z),
    hZ.1, ?_⟩
  intro Q hQ he
  exact hQ.not_ge (isMinOn_iff.mp hm Q ⟨hQ.le.trans hZ.1, he⟩)

end StrongAux

open StrongAux in
/-- A local nonnegative function with trace bounded above by a constant
times itself vanishes near any zero. Only the five coordinate jets enter. -/
theorem trace_strong_min {f : E → ℝ} {P : E} {K : ℝ}
    (hf : ∀ᶠ X in 𝓝 P, ContinuousAt f X ∧ 0 ≤ f X ∧ ∃ l, Trace f X l ∧ l ≤ K * f X)
    (hz : f P = 0) : ∀ᶠ X in 𝓝 P, f X = 0 := by
  filter_upwards [localize hf K] with Y hY
  by_contra hy
  obtain ⟨hk, hnear⟩ := hY
  have hc : ContinuousOn f {Q | s Y Q ≤ s Y P} :=
    fun Q hQ => (hnear Q hQ).self_of_nhds.1.continuousWithinAt
  obtain ⟨Z, hz', hu, hZ, hne⟩ := nearest_zero hc hz hy
  generalize he : s Y Z = u at hu hZ hne
  have hku := (mul_le_mul_of_nonneg_left hZ (abs_nonneg K)).trans hk
  have hcu : ContinuousOn f {Q | s Y Q ≤ u} := hc.mono fun _ h => le_trans h hZ
  have hp : ∀ Q, s Y Q < u → 0 < f Q := fun Q hQ =>
    lt_of_le_of_ne (hnear Q (hQ.le.trans hZ)).self_of_nhds.2.1 (hne Q hQ).symm
  obtain ⟨η, hη, hsep⟩ := choose_scale hu hcu hp
  let F := fun R => f R - η * B Y u R
  have hF : ContinuousOn F {Q | s Y Q ≤ u} :=
    hcu.sub (continuous_const.mul (B_cont Y u)).continuousOn
  obtain ⟨Q, hQ, hm⟩ := (sublevel_compact Y u).exists_isMinOn ⟨Z, he.le⟩ hF
  change s Y Q ≤ u at hQ
  have hv : F Q ≤ 0 := by
    have hzero : F Z = 0 := by simp [F, hz', B, he]
    exact (isMinOn_iff.mp hm Z he.le).trans_eq hzero
  have hlo : 9 * u / 10 < s Y Q := lt_of_not_ge fun h => hv.not_gt (hsep Q h)
  have hloc := hnear Q (hQ.trans hZ)
  obtain ⟨_, hnn, l, htr, hl⟩ := hloc.self_of_nhds
  -- The minimum is local even on s = u, since F is nonnegative just outside.
  have hmin : ∀ᶠ R in 𝓝 Q, F Q ≤ F R := by
    have hlt : s Y Q < 5 * u / 4 := by linarith only [hu, hQ]
    filter_upwards [hloc, ((s_cont Y).tendsto Q).eventually (eventually_lt_nhds hlt)]
      with R hR hr
    rcases le_total (s Y R) u with hr' | hr'
    · exact isMinOn_iff.mp hm R hr'
    · exact hv.trans (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hη.le
        (B_outside hr' hr)).trans hR.2.1))
  exact (strict_trace hu hku hη hlo hQ hnn hv).not_ge
    ((trace_compare htr (trace_B Y Q u η) hmin).trans hl)

end Nobili
