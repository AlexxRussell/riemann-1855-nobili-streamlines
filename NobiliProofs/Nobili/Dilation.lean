module

public import NobiliProofs.Nobili.Smooth
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-! Directional derivatives, path jets and the trace of a shifted dilation. -/

open Filter Topology
open scoped ContDiff
noncomputable section
namespace Nobili
namespace DilationAux

variable {H : E → ℝ} {P : E}

/-- The derivative in a fixed direction, as a scalar field. -/
def dir (U : E) (H : E → ℝ) (P : E) : ℝ := first H P U

theorem smooth_fderiv (hp : ContDiffAt ℝ ∞ H P) :
    ContDiffAt ℝ ∞ (fderiv ℝ H) P :=
  hp.fderiv_right (by simp)

theorem smooth_dir (hp : ContDiffAt ℝ ∞ H P) (U : E) :
    ContDiffAt ℝ ∞ (dir U H) P :=
  (smooth_fderiv hp).clm_apply (contDiffAt_const (c := U))

theorem dir_dir (hp : ContDiffAt ℝ ∞ H P) (U V : E) :
    dir V (dir U H) P = second H P V U := by
  have hf := ((smooth_fderiv hp).differentiableAt (by simp)).hasFDerivAt
  have h := (ContinuousLinearMap.apply ℝ ℝ U).hasFDerivAt.comp P hf
  exact congrArg (fun L : E →L[ℝ] ℝ => L V) h.fderiv

theorem jet_second_unique {f : ℝ → ℝ} {a b c d : ℝ} (h : Jet f a b) (k : Jet f c d) :
    b = d := by
  obtain ⟨g, hg, _, hg'⟩ := h
  obtain ⟨r, hr, _, hr'⟩ := k
  have he : g =ᶠ[𝓝 0] r := by
    filter_upwards [hg, hr] with t ht ht'
    exact ht.unique ht'
  exact hg'.unique (hr'.congr_of_eventuallyEq he)

end DilationAux

open DilationAux

theorem first_expand {H : E → ℝ} {P : E} (hp : ContDiffAt ℝ ∞ H P) (d : ℝ) (U : E) :
    first (expand d H) P U = second H P U (ray d P) + first H P U := by
  have hr : HasFDerivAt (ray d) (ContinuousLinearMap.id ℝ E) P :=
    (hasFDerivAt_id P).add_const ((0 : X), d)
  have hf := ((smooth_fderiv hp).differentiableAt (by simp)).hasFDerivAt
  have he : HasFDerivAt (expand d H) _ P := hf.clm_apply hr
  rw [first, he.fderiv]
  exact add_comm (first H P U) (second H P U (ray d P))

theorem path_jet {H : E → ℝ} {P : E} (hp : ContDiffAt ℝ ∞ H P) (U : E) :
    Jet (fun t => H (path P U t)) (first H P U) (second H P U U) := by
  have h0 : path P U 0 = P := by simp [path]
  have hpath (t : ℝ) : HasDerivAt (path P U) U t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const U).const_add P
  refine ⟨fun t => dir U H (path P U t), ?_, congrArg (dir U H) h0, ?_⟩
  · have ht : Tendsto (path P U) (𝓝 0) (𝓝 P) := by
      simpa only [h0] using (hpath 0).continuousAt.tendsto
    -- Only a finite order of smoothness needs to hold on a neighborhood.
    have h1 : ContDiffAt ℝ 1 H P := hp.of_le (by simp)
    filter_upwards [ht.eventually (h1.eventually (by simp))] with t h
    exact h.differentiableAt_one.hasFDerivAt.comp_hasDerivAt t (hpath t)
  · rw [← dir_dir hp U U]
    exact ((smooth_dir hp U).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt U

theorem trace_eq_sum {H : E → ℝ} {P : E} {l : ℝ} (hp : ContDiffAt ℝ ∞ H P) :
    Trace H P l ↔ (∑ i, second H P (unit i) (unit i)) = l := by
  constructor
  · rintro ⟨b, c, hj, rfl⟩
    exact Finset.sum_congr rfl fun i _ => jet_second_unique (path_jet hp (unit i)) (hj i)
  · intro hs
    exact ⟨fun i => first H P (unit i), fun i => second H P (unit i) (unit i),
      fun i => path_jet hp (unit i), hs⟩

namespace DilationAux

variable {H : E → ℝ} {P : E}

/-- The weighted dilation about the axis point with coordinate `-d`. -/
def dilate (d l : ℝ) (H : E → ℝ) (P : E) : ℝ := expand d H P + l * H P

theorem smooth_expand (hp : ContDiffAt ℝ ∞ H P) (d : ℝ) :
    ContDiffAt ℝ ∞ (expand d H) P := by
  have hr : ContDiffAt ℝ ∞ (ray d) P :=
    contDiffAt_id.add (contDiffAt_const (c := ((0 : X), d)))
  exact (smooth_fderiv hp).clm_apply hr

theorem smooth_dilate (hp : ContDiffAt ℝ ∞ H P) (d l : ℝ) :
    ContDiffAt ℝ ∞ (dilate d l H) P :=
  (smooth_expand hp d).add ((contDiffAt_const (c := l)).mul hp)

/-- Passing a fixed directional derivative through the dilation raises its weight by one. -/
theorem dir_dilate (hp : ContDiffAt ℝ ∞ H P) (d l : ℝ) (U : E) :
    dir U (dilate d l H) P = dilate d (l + 1) (dir U H) P := by
  have he := ((smooth_expand hp d).differentiableAt (by simp)).hasFDerivAt
  have hh := (hp.differentiableAt (by simp)).hasFDerivAt
  have h : dir U (dilate d l H) P = first (expand d H) P U + l * first H P U :=
    congrArg (fun L : E →L[ℝ] ℝ => L U) (he.add (hh.const_mul l)).fderiv
  have hs : second H P U (ray d P) = second H P (ray d P) U :=
    (contDiffAt_infty.mp hp 2).isSymmSndFDerivAt (by simp) U (ray d P)
  change _ = dir (ray d P) (dir U H) P + (l + 1) * first H P U
  rw [h, first_expand hp, hs, dir_dir hp]
  ring

/-- The first identity holds on a neighborhood, so we can differentiate it again. -/
theorem dir_dir_dilate (h : ∀ᶠ Q in 𝓝 P, ContDiffAt ℝ ∞ H Q) (d l : ℝ) (U : E) :
    dir U (dir U (dilate d l H)) P = dilate d (l + 2) (dir U (dir U H)) P := by
  have he : dir U (dilate d l H) =ᶠ[𝓝 P] dilate d (l + 1) (dir U H) :=
    h.mono fun _ hq => dir_dilate hq d l U
  calc
    _ = dir U (dilate d (l + 1) (dir U H)) P :=
      congrArg (fun L : E →L[ℝ] ℝ => L U) (he.fderiv_eq (𝕜 := ℝ))
    _ = _ := by
      rw [dir_dilate (smooth_dir h.self_of_nhds U), show l + 1 + 1 = l + 2 by ring]

theorem trace_dir {l : ℝ} (hp : ContDiffAt ℝ ∞ H P) :
    Trace H P l ↔ (∑ i, dir (unit i) (dir (unit i) H) P) = l := by
  simp only [trace_eq_sum hp, dir_dir hp]

theorem sum_dilate {F : Axis → E → ℝ} (hf : ∀ i, DifferentiableAt ℝ (F i) P) (d l : ℝ) :
    (∑ i, dilate d l (F i) P) = dilate d l (fun Q => ∑ i, F i Q) P := by
  have hs : expand d (fun Q => ∑ i, F i Q) P = ∑ i, expand d (F i) P := by
    unfold expand first
    rw [fderiv_fun_sum (A := F) (fun i _ => hf i)]
    exact map_sum (ContinuousLinearMap.apply ℝ ℝ (ray d P))
      (fun i => fderiv ℝ (F i) P) Finset.univ
  simp only [dilate, hs, Finset.sum_add_distrib, Finset.mul_sum]

theorem dilate_zero (hz : H =ᶠ[𝓝 P] (fun _ => 0)) (d l : ℝ) : dilate d l H P = 0 := by
  unfold dilate expand first
  rw [hz.fderiv_eq, hz.self_of_nhds]
  simp

end DilationAux

theorem regular_dilation {S : Set E} (ho : IsOpen S) {H : E → ℝ}
    (p : RegularField H S) (d l : ℝ) :
    RegularField (fun P => expand d H P + l * H P) S := by
  intro P hP
  have hp := (p P hP).1
  have h : ∀ᶠ Q in 𝓝 P, ContDiffAt ℝ ∞ H Q ∧ Trace H Q 0 := by
    filter_upwards [ho.mem_nhds hP] with Q hQ
    exact p Q hQ
  let F := fun i => dir (unit i) (dir (unit i) H)
  have hf (i : Axis) : DifferentiableAt ℝ (F i) P :=
    (smooth_dir (smooth_dir hp (unit i)) (unit i)).differentiableAt (by simp)
  have hz : (fun Q => ∑ i, F i Q) =ᶠ[𝓝 P] (fun _ => 0) :=
    h.mono fun _ hq => (trace_dir hq.1).mp hq.2
  have hd := smooth_dilate hp d l
  refine ⟨hd, (trace_dir hd).mpr ?_⟩
  calc
    _ = ∑ i, dilate d (l + 2) (F i) P :=
      Finset.sum_congr rfl fun i _ => dir_dir_dilate (h.mono fun _ hq => hq.1) d l (unit i)
    _ = dilate d (l + 2) (fun Q => ∑ i, F i Q) P := sum_dilate hf d (l + 2)
    _ = 0 := dilate_zero hz d (l + 2)

end Nobili
