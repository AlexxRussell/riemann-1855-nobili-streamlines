module

public import NobiliProofs.Slab.Series

@[expose] public section

/-! Termwise differentiation, with a common neighbourhood at each finite order. -/

open Filter Topology Set Metric
open scoped ContDiff
noncomputable section
namespace Nobili.Images.Profile

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {p : E} {f : ℤ → E → F}

theorem converges (h : Profile f p) : Summable (fun n => f n p) := by
  obtain ⟨u,hu,hb⟩ := h.majorant
  exact Summable.of_norm_bounded hu hb.self_of_nhds

theorem derivatives (h : Profile f p) :
    ∃ U ∈ 𝓝 p, ∀ y ∈ U, HasFDerivAt (fun x => ∑' n, f n x)
      (∑' n, fderiv ℝ (f n) y) y := by
  obtain ⟨u,hu,hb⟩ := h.differential.majorant
  obtain ⟨d,hd,hs⟩ := Metric.mem_nhds_iff.mp (h.differentiable.and hb)
  refine ⟨ball p d,ball_mem_nhds p hd,fun y hy => ?_⟩
  exact hasFDerivAt_tsum_of_isPreconnected hu isOpen_ball (convex_ball p d).isPreconnected
    (fun n x hx => ((hs hx).1 n).hasFDerivAt) (fun n _ hx => (hs hx).2 n)
    (mem_ball_self hd) h.converges hy

theorem derivative (h : Profile f p) :
    HasFDerivAt (fun x => ∑' n, f n x) (∑' n, fderiv ℝ (f n) p) p := by
  obtain ⟨U,hU,he⟩ := h.derivatives
  exact he _ (mem_of_mem_nhds hU)

theorem smooth_order (m : ℕ) (h : Profile f p) :
    ContDiffAt ℝ m (fun x => ∑' n, f n x) p := by
  induction m generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffAt_zero]
    obtain ⟨U,hU,he⟩ := h.derivatives
    exact ⟨U,hU,fun _ hy => (he _ hy).continuousAt.continuousWithinAt⟩
  | succ m ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨_,h.derivatives,ih h.differential⟩

theorem smooth (h : Profile f p) :
    ContDiffAt ℝ ∞ (fun x => ∑' n, f n x) p :=
  contDiffAt_infty.mpr fun n => h.smooth_order n

theorem along (h : Profile f p) (e : E) :
    (fun y => fderiv ℝ (fun x => ∑' n, f n x) y e) =ᶠ[𝓝 p]
      fun y => ∑' n, fderiv ℝ (f n) y e := by
  obtain ⟨U,hU,he⟩ := h.derivatives
  obtain ⟨u,hu,hb⟩ := h.differential.majorant
  filter_upwards [hU,hb] with y hy hyd
  have hs : Summable (fun n => fderiv ℝ (f n) y) := Summable.of_norm_bounded hu hyd
  rw [(he _ hy).fderiv]
  exact (ContinuousLinearMap.apply ℝ F e).map_tsum hs

omit [CompleteSpace F] in
theorem partials (h : Profile f p) (e : E) :
    Profile (fun n y => fderiv ℝ (f n) y e) p :=
  h.differential.apply_map (ContinuousLinearMap.apply ℝ F e)

theorem second (h : Profile f p) (e : E) :
    fderiv ℝ (fun y => fderiv ℝ (fun x => ∑' n, f n x) y e) p e =
      ∑' n, fderiv ℝ (fun y => fderiv ℝ (f n) y e) p e := by
  rw [(h.along e).fderiv_eq]
  exact ((h.partials e).along e).self_of_nhds

end Nobili.Images.Profile
