module

public import NobiliProofs.Nobili.Barrier
public import NobiliProofs.Nobili.Small
public import NobiliProofs.Nobili.Variation

@[expose] public section

/-! Midpoint convexity on the complete extended domain, including any singular endpoint. -/

open Filter Topology
noncomputable section
namespace Nobili

variable {H : E → ℝ} {a h c ε : ℝ} {P Q : E}

theorem trace_pert (p : Profile H a h c) (hr : reg a h c P) (ε : ℝ) :
    Trace (pert H a h ε) P (-2 * ε) := by
  have tr := ((p.harmonic P hr).scale (1+ε)).add
    ((trace_barrier (h := h) p.height hr.2).scale ε)
  rw [show (1+ε)*0+ε*(-2) = -2 * ε by ring] at tr
  exact tr

theorem pert_comparison (p : Profile H a h c) (he : 0 < ε)
    (hx : body a h c P) (hy : body a h c Q) :
    value (pert H a h ε) a (mid P Q) ≤ mean (value H a P) (value H a Q) := by
  by_contra! hbad
  obtain ⟨k,hk,hg,hd⟩ := p.growth
  obtain ⟨δ,hs,hsb⟩ := small_cost p he hk hd
  obtain ⟨X,Y,μ,hc⟩ := attainment p he hk hg hs hsb hx hy hbad
  exact contact_impossible p he hc (pert_pos p he hc.2.2.1) (trace_pert p hc.2.2.1 ε)

theorem midpoint_bound (p : Profile H a h c)
    (hx : body a h c P) (hy : body a h c Q) :
    value H a (mid P Q) ≤ mean (value H a P) (value H a Q) := by
  rcases mid_body p hx hy with hs | hr
  · rw [value_seg H hs]
    exact mean_nn (value_nonneg _ _ _) (value_nonneg _ _ _)
  let M := mid P Q
  have ht : Tendsto (fun ε => pert H a h ε M) (𝓝[>] (0 : ℝ)) (𝓝 (H M)) := by
    have hc : Continuous (fun ε => pert H a h ε M) := by unfold pert; fun_prop
    simpa only [pert, add_zero, one_mul, zero_mul] using
      (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  rw [value_reg H hr]
  apply le_of_tendsto (ht.sqrt.inv₀ (Real.sqrt_pos.mpr (p.pos M hr)).ne')
  filter_upwards [self_mem_nhdsWithin] with ε he
  have hm := pert_comparison p (show 0 < ε from he) hx hy
  rwa [value_reg _ hr] at hm

theorem value_second_nonnegative {P V : E} {b q : ℝ}
    (p : Profile H a h c) (hr : reg a h c P)
    (hj : Jet (fun t : ℝ => value H a (P + t • V)) b q) : 0 ≤ q := by
  let g := fun t : ℝ => value H a (P + t • V)
  have hjet : Jet g b q := hj
  have hc : Continuous (fun t : ℝ => P + t • V) := by fun_prop
  have hev : ∀ᶠ t : ℝ in 𝓝 0, reg a h c (P + t • V) :=
    hc.continuousAt.eventually ((reg_open a h c).eventually_mem (by simpa using hr))
  have hem : ∀ᶠ t : ℝ in 𝓝 0, reg a h c (P + (-1*t) • V) := by
    have cm : Continuous (fun t : ℝ => P + (-1*t) • V) := by fun_prop
    exact cm.continuousAt.eventually ((reg_open a h c).eventually_mem (by simpa using hr))
  have hm : ∀ᶠ t : ℝ in 𝓝 0, 2 * value H a P ≤ g t + g (-1*t) := by
    filter_upwards [hev, hem] with t hx hy
    have hl := midpoint_bound p (Or.inr hx) (Or.inr hy)
    rw [show mid (P + t • V) (P + (-1*t) • V) = P by unfold mid; module] at hl
    unfold mean at hl
    unfold g
    linarith
  have he : 2 * value H a P = g 0 + g (-1*0) := by simp [g, two_mul]
  have hs := ((Jet.const (2 * value H a P)).touch (hjet.add (hjet.rescale (-1))) he hm).2
  linarith

end Nobili
