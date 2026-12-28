module

public import NobiliProofs.Nobili.Defs
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

open Filter Topology
noncomputable section
namespace Nobili

variable {f g : ℝ → ℝ} {b c d e : ℝ}

theorem Jet.const (u : ℝ) : Jet (fun _ => u) 0 0 :=
  ⟨fun _ => 0, Eventually.of_forall fun t => hasDerivAt_const t u, rfl, hasDerivAt_const 0 0⟩

theorem Jet.add (hf : Jet f b c) (hg : Jet g d e) : Jet (fun t => f t + g t) (b+d) (c+e) := by
  obtain ⟨u, hu, hu0, du⟩ := hf
  obtain ⟨v, hv, hv0, dv⟩ := hg
  refine ⟨fun t => u t + v t, ?_, by simp only [hu0, hv0], du.add dv⟩
  filter_upwards [hu, hv] with t h k
  exact h.add k

theorem Jet.scale (hf : Jet f b c) (s : ℝ) : Jet (fun t => s * f t) (s*b) (s*c) := by
  obtain ⟨u, hu, hu0, du⟩ := hf
  exact ⟨fun t => s * u t, hu.mono fun _ h => h.const_mul s, by simp only [hu0], du.const_mul s⟩

theorem Jet.rescale (hf : Jet f b c) (s : ℝ) : Jet (fun t => f (s*t)) (s*b) (s^2*c) := by
  obtain ⟨u, hu, hu0, du⟩ := hf
  have hs (t : ℝ) : HasDerivAt (fun r => s * r) s t := hasDerivAt_const_mul s
  have hlim : Tendsto (fun t => s * t) (𝓝 0) (𝓝 0) := by
    simpa using (hs 0).continuousAt.tendsto
  refine ⟨fun t => u (s * t) * s, ?_, ?_, ?_⟩
  · filter_upwards [hlim.eventually hu] with t ht
    exact ht.comp t (hs t)
  · simp only [mul_zero, hu0]
    exact mul_comm _ _
  · have hd := du.comp_of_eq 0 (hs 0) (mul_zero s).symm
    exact (hd.mul_const s).congr_deriv (by ring)

theorem Jet.congr (hf : Jet f b c) (he : f =ᶠ[𝓝 0] g) : Jet g b c := by
  obtain ⟨u, hu, hu0, du⟩ := hf
  refine ⟨u, ?_, hu0, du⟩
  filter_upwards [hu, he.eventuallyEq_nhds] with t ht heq
  exact ht.congr_of_eventuallyEq heq.symm

theorem Jet.strict (hf : Jet f 0 c) (hc : c < 0) : ∀ᶠ t in 𝓝 0, t ≠ 0 → f t < f 0 := by
  obtain ⟨u, hu, hu0, du⟩ := hf
  have he : deriv f =ᶠ[𝓝 0] u := hu.mono fun _ ht => ht.deriv
  have h₂ : deriv (deriv f) 0 = c := (du.congr_of_eventuallyEq he).deriv
  have hmax : ∀ᶠ t in 𝓝 0, f t ≤ f 0 :=
    isLocalMax_of_deriv_deriv_neg (h₂.trans_lt hc) (he.eq_of_nhds.trans hu0)
      hu.self_of_nhds.continuousAt
  -- Another maximizer nearby would give a second zero of u.
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), u t ≠ 0 := du.eventually_ne hc.ne
  filter_upwards [hu, hmax.eventually_nhds, eventually_nhdsWithin_iff.mp hne] with t ht hm hn
  intro ht0
  apply lt_of_not_ge
  intro hle
  have hmt : IsLocalMax f t := hm.mono fun _ h => h.trans hle
  exact hn ht0 (hmt.hasDerivAt_eq_zero ht)

theorem Jet.touch (hf : Jet f b c) (hg : Jet g d e) (he : f 0 = g 0)
    (hle : ∀ᶠ t in 𝓝 0, f t ≤ g t) : b = d ∧ c ≤ e := by
  have hj : Jet (fun t => g t - f t) (d - b) (e - c) := by
    simpa only [neg_one_mul, sub_eq_add_neg] using hg.add (hf.scale (-1))
  have hmin : ∀ᶠ t in 𝓝 0, g 0 - f 0 ≤ g t - f t := by
    rw [he, sub_self]
    exact hle.mono fun _ h => sub_nonneg.mpr h
  have hz : d - b = 0 := by
    obtain ⟨u, hu, hu0, _⟩ := hj
    have hm : IsLocalMin (fun t => g t - f t) 0 := hmin
    exact hu0.symm.trans (hm.hasDerivAt_eq_zero hu.self_of_nhds)
  refine ⟨(sub_eq_zero.mp hz).symm, le_of_not_gt ?_⟩
  intro h
  rw [hz] at hj
  have hs : ∀ᶠ t in 𝓝[≠] (0 : ℝ), g t - f t < g 0 - f 0 :=
    eventually_nhdsWithin_iff.mpr (hj.strict (sub_neg.mpr h))
  obtain ⟨t, ht, hlt⟩ := (hs.and (hmin.filter_mono nhdsWithin_le_nhds)).exists
  exact ht.not_ge hlt

theorem Jet.power (hf : Jet f b c) (hu : 0 < f 0) :
    ∃ p q, Jet (fun t => (Real.sqrt (f t))⁻¹) p q ∧
      q = 3 * p^2 / (Real.sqrt (f 0))⁻¹ - c * ((Real.sqrt (f 0))⁻¹)^3 / 2 := by
  obtain ⟨u, hd, _, du⟩ := hf
  let v := fun t => (Real.sqrt (f t))⁻¹
  have hpos : ∀ᶠ t in 𝓝 0, 0 < f t :=
    hd.self_of_nhds.continuousAt.tendsto.eventually (eventually_gt_nhds hu)
  have hv : ∀ᶠ t in 𝓝 0, HasDerivAt v (-u t * v t ^ 3 / 2) t := by
    filter_upwards [hd, hpos] with t ht hp
    have hn := (Real.sqrt_pos.mpr hp).ne'
    refine ((ht.sqrt hp.ne').inv hn).congr_deriv ?_
    simp only [v, div_eq_mul_inv, mul_inv_rev, ← inv_pow]
    ring
  let p := -u 0 * v 0 ^ 3 / 2
  refine ⟨p, 3 * p^2 / v 0 - c * v 0 ^ 3 / 2, ⟨fun t => -u t * v t ^ 3 / 2, hv, rfl, ?_⟩, rfl⟩
  have hn : v 0 ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hu).ne'
  refine ((du.neg.mul (hv.self_of_nhds.pow 3)).div_const 2).congr_deriv ?_
  simp only [Pi.neg_apply, Pi.pow_apply, p]
  field_simp
  ring

end Nobili
