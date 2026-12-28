module

public import NobiliProofs.Nobili.Positive
public import NobiliProofs.Nobili.Strong

@[expose] public section

/-!
# Strictness from the minimum principle

Write A and B for the first and second dilation fields. The test function
μ A² - B has trace bounded above by a locally bounded multiple of itself.
Its zero set agrees locally with the common zeros of A and B.
-/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili

variable {H : E → ℝ} {a h c d μ : ℝ} {P : E}

theorem Jet.square {f : ℝ → ℝ} {b c : ℝ} (hj : Jet f b c) :
    Jet (fun t => (f t)^2) (2 * f 0 * b) (2 * b^2 + 2 * f 0 * c) := by
  obtain ⟨g,hg,hb,hd⟩ := hj
  refine ⟨fun t => 2 * f t * g t, ?_, by simp only [hb], ?_⟩
  · filter_upwards [hg] with t ht
    exact (ht.pow 2).congr_deriv (by simp)
  · refine ((hg.self_of_nhds.const_mul 2).mul hd).congr_deriv ?_
    rw [hb]
    ring

theorem trace_square (hp : ContDiffAt ℝ ∞ H P) (ht : Trace H P 0) :
    Trace (fun Q => H Q ^ 2) P (2 * ∑ i, first H P (unit i) ^ 2) := by
  refine ⟨fun i => 2 * H P * first H P (unit i),
    fun i => 2 * first H P (unit i) ^ 2 + 2 * H P * second H P (unit i) (unit i), ?_, ?_⟩
  · intro i
    simpa only [path_zero, line, path, zero_smul, add_zero] using (path_jet hp (unit i)).square
  · have he := (trace_eq_sum hp).mp ht
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, he, mul_zero, add_zero]

def test (H : E → ℝ) (d μ : ℝ) (P : E) : ℝ :=
  μ * field d H P ^ 2 - secondField d H P

def factor (H : E → ℝ) (P : E) (i : Axis) : ℝ :=
  (18 * first H P (unit i) ^ 2 + 2 * form H P (unit i) (unit i)) / (2 * H P)

def bound (H : E → ℝ) (μ : ℝ) (P : E) : ℝ :=
  2 * μ * ∑ i, factor H P i

theorem factor_cont (hp : ContDiffAt ℝ ∞ H P) (hr : 0 < H P) (i : Axis) :
    ContinuousAt (fun Q => factor H Q i) P := by
  have dh : ContDiffAt ℝ ∞ (fderiv ℝ H) P := hp.fderiv_right (by simp)
  have ddh : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ H)) P := dh.fderiv_right (by simp)
  have ha : ContinuousAt (fun Q => first H Q (unit i)) P :=
    dh.continuousAt.clm_apply continuousAt_const
  have hb : ContinuousAt (fun Q => second H Q (unit i) (unit i)) P :=
    (ddh.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
  have hc : ContinuousAt (fun Q => form H Q (unit i) (unit i)) P :=
    ((continuousAt_const.mul ha).mul ha).sub ((continuousAt_const.mul hp.continuousAt).mul hb)
  exact ((continuousAt_const.mul (ha.pow 2)).add (continuousAt_const.mul hc)).div
    (continuousAt_const.mul hp.continuousAt) (by change (2:ℝ) * H P ≠ 0; positivity)

theorem bound_cont (hp : ContDiffAt ℝ ∞ H P) (hr : 0 < H P) (μ : ℝ) :
    ContinuousAt (bound H μ) P := by
  unfold bound
  refine continuousAt_const.mul ?_
  exact tendsto_finsetSum (f := fun i Q => factor H Q i) _ fun i _ => (factor_cont hp hr i).tendsto

theorem test_trace (p : Profile H a h c) (hs : SmoothOn H a h c)
    (hr : reg a h c P) (d μ : ℝ) :
    Trace (test H d μ) P (2 * μ * ∑ i, first (field d H) P (unit i) ^ 2) := by
  obtain ⟨ha,hb⟩ := fields p hs d
  have ht := ((trace_square (ha P hr).1 (ha P hr).2).scale μ).add ((hb P hr).2.scale (-1))
  rw [mul_zero,add_zero,← mul_assoc, mul_comm μ (2:ℝ)] at ht
  unfold test
  simpa only [neg_one_mul, sub_eq_add_neg] using ht

theorem test_estimate (p : Profile H a h c) (hs : SmoothOn H a h c)
    (hr : reg a h c P) (d : ℝ) (hm : 0 < μ) (hk : 4 ≤ 2 * H P * μ) :
    (2 * μ * ∑ i, first (field d H) P (unit i) ^ 2) ≤ bound H μ P * test H d μ P := by
  unfold bound
  rw [mul_assoc (2 * μ), Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2*μ)
  exact Finset.sum_le_sum fun i _ => variation_gradient (p.pos P hr) hk
    (ray_nonneg p hs hr d) (form_nonneg p hs hr (unit i)) (form_mixed p hs hr d (unit i))

theorem zeros_open (p : Profile H a h c) (hs : SmoothOn H a h c) (d : ℝ) :
    IsOpen (zeros H a h c d) := by
  apply isOpen_iff_mem_nhds.mpr
  intro P hz
  have hP : reg a h c P := hz.1
  have hv := p.pos P hP
  let μ := 3 / H P
  have hm : 0 < μ := by unfold μ; positivity
  have hk : 4 < 2 * H P * μ := by
    unfold μ
    rw [mul_assoc, mul_div_cancel₀ _ hv.ne']
    norm_num
  let K := bound H μ P + 1
  have hbound : ∀ᶠ Q in 𝓝 P, bound H μ Q < K :=
    (bound_cont (hs P hP) hv μ).eventually (eventually_lt_nhds (lt_add_one _))
  have hgood : ∀ᶠ Q in 𝓝 P, reg a h c Q ∧ 4 ≤ 2 * H Q * μ := by
    have hc : ContinuousAt (fun Q => 2 * H Q * μ) P :=
      (continuousAt_const.mul (hs P hP).continuousAt).mul continuousAt_const
    exact ((reg_open a h c).eventually_mem hP).and
      ((hc.eventually (eventually_gt_nhds hk)).mono fun _ h => h.le)
  have h0 : test H d μ P = 0 := by simp [test, hz.2.1, hz.2.2]
  have hev : ∀ᶠ Q in 𝓝 P, test H d μ Q = 0 := by
    apply trace_strong_min (K := K) _ h0
    filter_upwards [hgood,hbound] with Q hq hb
    obtain ⟨ha,hb'⟩ := fields p hs d
    have hnn : 0 ≤ test H d μ Q :=
      variation_nonneg (p.pos Q hq.1) hq.2 (ray_nonneg p hs hq.1 d)
    refine ⟨?_,hnn,_,test_trace p hs hq.1 d μ,?_⟩
    · exact (continuousAt_const.mul ((ha Q hq.1).1.continuousAt.pow 2)).sub
        (hb' Q hq.1).1.continuousAt
    · exact (test_estimate p hs hq.1 d hm hq.2).trans (mul_le_mul_of_nonneg_right hb.le hnn)
  filter_upwards [hgood,hev] with Q hq he
  exact ⟨hq.1,vanishing_test hq.2 (ray_nonneg p hs hq.1 d) he⟩

theorem no_double_zero (p : Profile H a h c) (hs : SmoothOn H a h c)
    (hr : reg a h c P) (hp : P.1 ≠ 0) (d : ℝ) (ha : field d H P = 0) :
    secondField d H P ≠ 0 := by
  obtain ⟨hf,hg⟩ := fields p hs d
  exact fun hb => escape p (fun _ hx => (hs _ hx).differentiableAt (by simp))
    (fun _ hx => (hf _ hx).1.continuousAt) (fun _ hx => (hg _ hx).1.continuousAt)
    (zeros_open p hs d) hp ⟨hr,ha,hb⟩

end Nobili
