module

public import NobiliProofs.Nobili.Attainment
public import NobiliProofs.Nobili.Jets
public import Mathlib.Tactic.Module

@[expose] public section

/-! No stationary positive excess can occur. The endpoint displacements in the
second variation are their absolute costs times the same coordinate vector.
Thus a singular endpoint stays fixed throughout. -/

open Filter Topology
noncomputable section
namespace Nobili

variable {a h c ε μ : ℝ} {P Q : E} {H J : E → ℝ}

def Dynamics (H : E → ℝ) (a : ℝ) (P : E) (l : ℝ) (b d : Axis → ℝ) : Prop :=
  (∀ i, Jet (fun t => value H a (line P i t)) (b i) (d i)) ∧
  value H a P * ∑ i, d i = 3 * (∑ i, b i ^ 2) - l * value H a P ^ 4 / 2

theorem cost_law {l : ℝ} (hr : reg a h c P) (hp : 0 < H P) (ht : Trace H P l) :
    ∃ b d, Dynamics H a P l b d := by
  obtain ⟨x,y,t,rfl⟩ := ht
  have single : ∀ i, ∃ b d, Jet (fun t => value H a (line P i t)) b d ∧
      value H a P * d = 3 * b ^ 2 - (y i) * value H a P ^ 4 / 2 := by
    intro i
    have h₀ : 0 < H (line P i 0) := by simpa using hp
    obtain ⟨b,d,hd,he⟩ := (t i).power h₀
    refine ⟨b,d,hd.congr ?_, ?_⟩
    · have hs : ∀ᶠ s in 𝓝 (0 : ℝ), reg a h c (line P i s) :=
        (line_cont P i).continuousAt.eventually ((reg_open a h c).eventually_mem (by simpa using hr))
      exact hs.mono (fun _ hw => (value_reg H hw).symm)
    · simp only [line_zero] at he
      rw [value_reg H hr, he]
      change cost H P * (3 * b ^ 2 / cost H P - y i * cost H P ^ 3 / 2) =
        3 * b ^ 2 - y i * cost H P ^ 4 / 2
      have hn := (cost_pos hp).ne'
      field_simp
  choose b d hjet he using single
  refine ⟨b, d, hjet, ?_⟩
  rw [Finset.mul_sum]
  simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul]

theorem Contact.swap (hc : Contact H J a h c P Q μ) : Contact H J a h c Q P μ := by
  obtain ⟨x,y,hr,hm,hd,hg,mx⟩ := hc
  refine ⟨y,x,?_,hm,?_,?_,mx⟩
  · rwa [mid_comm]
  · simpa only [mean, add_comm (value H a Q)] using hd
  · rw [mid_comm, hg]
    simp only [mean, add_comm (value H a Q)]

theorem moving_mid (P Q : E) (i : Axis) (u v t : ℝ) :
    mid (line P i (u*t)) (line Q i (v*t)) = line (mid P Q) i (mean u v * t) := by
  unfold mid line mean
  module

private theorem pair_touch {x y z : ℝ → ℝ} {p q r s b d : ℝ}
    (hz : Jet z b d) (hx : Jet x p q) (hy : Jet y r s)
    (he : z 0 = μ * mean (x 0) (y 0))
    (hm : ∀ᶠ t in 𝓝 0, z t ≤ μ * mean (x t) (y t)) :
    b = (μ / 2) * (p + r) ∧ d ≤ (μ / 2) * (q + s) := by
  have hj := (hx.add hy).scale (μ/2)
  apply hz.touch hj
  · rw [he]
    unfold mean
    ring
  · filter_upwards [hm] with t h
    exact h.trans_eq (by unfold mean; ring)

private theorem stationary {b d x y : Axis → ℝ}
    (hc : Contact H J a h c P Q μ)
    (hr : reg a h c P) (hx : Dynamics H a P 0 x y)
    (hm : Dynamics J a (mid P Q) (-2 * ε) b d) (i : Axis) :
    b i = μ * x i := by
  obtain ⟨_,q,_,_,_,he,mx⟩ := hc
  have ht := (hx.1 i).rescale 2
  have ep : ∀ᶠ t in 𝓝 (0 : ℝ), reg a h c (line P i (2*t)) := by
    have hg : Continuous (fun t : ℝ => line P i (2*t)) :=
      (line_cont P i).comp (continuous_const.mul continuous_id)
    exact hg.continuousAt.eventually ((reg_open a h c).eventually_mem (by simpa using hr))
  have he' : value J a (line (mid P Q) i 0) =
      μ * mean (value H a (line P i (2*0))) (value H a Q) := by simp [he]
  have hl : ∀ᶠ t in 𝓝 (0 : ℝ), value J a (line (mid P Q) i t) ≤
      μ * mean (value H a (line P i (2*t))) (value H a Q) := by
    filter_upwards [ep] with t ht'
    have h := mx _ _ (Or.inr ht') q
    have eq := moving_mid P Q i 2 0 t
    norm_num [mean] at eq
    rw [← eq]
    exact h
  have ht' := (pair_touch (hm.1 i) ht (Jet.const (value H a Q)) he' hl).1
  linarith

def Moves (H : E → ℝ) (a h c : ℝ) (P : E) (p q : Axis → ℝ) : Prop :=
  (∀ i, Jet (fun t => value H a (line P i (value H a P * t))) (p i) (q i)) ∧
  (∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), body a h c (line P i (value H a P * t)))

private theorem movement {b d : Axis → ℝ} (p : Profile H a h c)
    (hc : Contact H J a h c P Q μ) (hm : Dynamics J a (mid P Q) (-2 * ε) b d) :
    ∃ x y, Moves H a h c P x y ∧
      μ ^ 2 * (∑ i, y i) = 3 * value H a P * (∑ i, b i ^ 2) := by
  rcases hc.1 with hs | hr
  · refine ⟨fun _ => 0, fun _ => 0, ⟨?_, ?_⟩, ?_⟩
    · intro i
      simpa only [value_seg H hs, zero_mul, line_zero] using Jet.const (value H a P)
    · intro i
      simp only [value_seg H hs, zero_mul, line_zero]
      exact Eventually.of_forall (fun _ => Or.inl hs)
    · simp [value_seg H hs]
  obtain ⟨x,y,hy⟩ := cost_law hr (p.pos P hr) (p.harmonic P hr)
  let u := value H a P
  refine ⟨fun i => u*x i, fun i => u^2*y i, ⟨fun i => (hy.1 i).rescale u, ?_⟩, ?_⟩
  · intro i
    have hg : Continuous (fun t : ℝ => line P i (u*t)) :=
      (line_cont P i).comp (continuous_const.mul continuous_id)
    have ev : ∀ᶠ t in 𝓝 (0 : ℝ), reg a h c (line P i (u*t)) :=
      hg.continuousAt.eventually ((reg_open a h c).eventually_mem (by simpa using hr))
    exact ev.mono (fun _ ht => Or.inr ht)
  · have h₁ : u * (∑ i, y i) = 3 * (∑ i, x i ^ 2) := by
      simpa only [zero_mul, zero_div, sub_zero] using hy.2
    have h₂ : (∑ i, b i ^ 2) = μ ^ 2 * (∑ i, x i ^ 2) := by
      simp_rw [stationary hc hr hy hm, mul_pow, ← Finset.mul_sum]
    rw [← Finset.mul_sum, h₂]
    change μ ^ 2 * (u ^ 2 * ∑ i, y i) = 3 * u * (μ ^ 2 * ∑ i, x i ^ 2)
    linear_combination μ ^ 2 * u * h₁

private theorem second_test {b d x y z w : Axis → ℝ}
    (hc : Contact H J a h c P Q μ)
    (hm : Dynamics J a (mid P Q) (-2 * ε) b d)
    (hx : Moves H a h c P x y) (hz : Moves H a h c Q z w) :
    mean (value H a P) (value H a Q) ^ 2 * (∑ i, d i) ≤
      (μ/2) * ((∑ i, y i) + ∑ i, w i) := by
  obtain ⟨_,_,_,_,_,he,mx⟩ := hc
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hd := (hm.1 i).rescale (mean (value H a P) (value H a Q))
  have eq : value J a (line (mid P Q) i (mean (value H a P) (value H a Q)*0)) =
      μ * mean (value H a (line P i (value H a P * 0)))
        (value H a (line Q i (value H a Q * 0))) := by simp [he]
  apply (pair_touch hd (hx.1 i) (hz.1 i) eq ?_).2
  filter_upwards [hx.2 i, hz.2 i] with t hp hq
  rw [← moving_mid]
  exact mx _ _ hp hq

theorem contact_impossible (p : Profile H a h c) (he : 0 < ε)
    (hc : Contact H J a h c P Q μ) (hj : 0 < J (mid P Q))
    (ht : Trace J (mid P Q) (-2 * ε)) : False := by
  obtain ⟨b,d,hm⟩ := cost_law hc.2.2.1 hj ht
  obtain ⟨x,y,hx,hp⟩ := movement p hc hm
  have hm' : Dynamics J a (mid Q P) (-2 * ε) b d := by rwa [mid_comm]
  obtain ⟨z,w,hz,hq⟩ := movement p hc.swap hm'
  have hs := second_test hc hm hx hz
  obtain ⟨_,_,_,hμ,hd,eq,_⟩ := hc
  have e := hm.2
  rw [eq] at e
  have mul := mul_le_mul_of_nonneg_left hs (show 0 ≤ μ by linarith)
  let D := mean (value H a P) (value H a Q)
  have hD : (value H a P + value H a Q) = 2 * D := by unfold D mean; ring
  have bad : D * (μ * D * (∑ i, d i)) ≤ 3 * D * (∑ i, b i ^ 2) := by
    change μ * (D ^ 2 * (∑ i, d i)) ≤ _ at mul
    linear_combination mul + hp / 2 + hq / 2 + (3 / 2 * (∑ i, b i ^ 2)) * hD
  have hpD : 0 < D := hd
  have hmD : 0 < μ * D := mul_pos (zero_lt_one.trans hμ) hpD
  have hstrict := mul_pos (mul_pos hpD he) (pow_pos hmD 4)
  change μ * D * (∑ i, d i) = 3 * (∑ i, b i ^ 2) - _ * (μ * D) ^ 4 / 2 at e
  rw [e] at bad
  linarith only [hstrict,bad]

end Nobili
