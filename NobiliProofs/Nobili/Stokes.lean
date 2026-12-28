module

public import NobiliProofs.Nobili.Current
public import NobiliProofs.Nobili.Dilation
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-! Harmonicity of the regular stream quotient in four transverse dimensions. -/

open Filter Topology
open scoped ContDiff
noncomputable section
namespace Nobili
open DilationAux

namespace StokesAux

variable {U H : E → ℝ} {a h c : ℝ} {P : E}

def weight (P : E) : ℝ := 2 * ‖P.1‖ ^ 2

def D (U H : E → ℝ) (P : E) : ℝ := dir (unit none) U P + 4 * H P

theorem dir_weighted (hf : ContDiffAt ℝ ∞ H P) (V : E) :
    dir V (fun Q => weight Q * H Q) P =
      weight P * dir V H P + 4 * inner ℝ P.1 V.1 * H P := by
  have hw : HasFDerivAt weight _ P :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := P)).norm_sq.const_mul 2
  have hd := hw.fun_mul (hf.differentiableAt (by simp)).hasFDerivAt
  rw [dir, first, hd.fderiv]
  simp [dir, first, two_smul]
  ring

theorem dir_stream (hf : ContDiffAt ℝ ∞ H P) (V : E) :
    first (stream H) P V =
      -(weight P * dir V H P + 4 * inner ℝ P.1 V.1 * H P) := by
  change fderiv ℝ (fun Q => 2 - weight Q * H Q) P V = _
  rw [fderiv_const_sub, neg_apply]
  exact congrArg Neg.neg (dir_weighted hf V)

theorem inner_unit (P : E) (i : Fin 4) :
    inner ℝ P.1 (unit (some i)).1 = P.1 i := by
  simp [unit, EuclideanSpace.inner_single_right]

theorem transverse (p : Current U H a h c) (hp : reg a h c P) (hn : P.1 ≠ 0) (i : Fin 4) :
    weight P * dir (unit (some i)) H P = -(P.1 i * D U H P) := by
  have he := p.transverse P hp.1 hn i
  rw [dir_stream (p.smooth P hp), inner_unit] at he
  unfold D
  change _ = P.1 i * dir (unit none) U P at he
  linear_combination -he

theorem vertical (p : Current U H a h c) (hp : reg a h c P) (hn : P.1 ≠ 0) :
    weight P * dir (unit none) H P = dir (P.1, 0) U P := by
  have he := p.vertical P hp.1 hn
  rw [dir_stream (p.smooth P hp)] at he
  simpa [unit, dir] using he

theorem near_off_axis (hp : reg a h c P) (hn : P.1 ≠ 0) :
    ∀ᶠ Q in 𝓝 P, reg a h c Q ∧ Q.1 ≠ 0 :=
  ((reg_open a h c).eventually_mem hp).and (continuous_fst.continuousAt.eventually_ne hn)

theorem dir_coord_D (hu : ContDiffAt ℝ ∞ U P) (hh : ContDiffAt ℝ ∞ H P) (i : Fin 4) :
    dir (unit (some i)) (fun Q => Q.1 i * D U H Q) P =
      P.1 i * (dir (unit (some i)) (dir (unit none) U) P +
        4 * dir (unit (some i)) H P) + D U H P := by
  let L : E →L[ℝ] ℝ := (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ X ℝ)
  have hd : HasFDerivAt (D U H) _ P :=
    ((smooth_dir hu (unit none)).differentiableAt (by simp)).hasFDerivAt.add
      (((hh.differentiableAt (by simp)).hasFDerivAt).const_mul 4)
  have he : HasFDerivAt (fun Q : E => Q.1 i * D U H Q) _ P := L.hasFDerivAt.mul hd
  rw [dir, first, he.fderiv]
  change P.1 i * (dir (unit (some i)) (dir (unit none) U) P +
    4 * dir (unit (some i)) H P) + D U H P * (unit (some i)).1 i = _
  rw [show (unit (some i)).1 i = 1 by simp [unit], mul_one]

/-- The product rules for the weight and for the coordinate times D each contribute
four times the coordinate times the corresponding derivative of H. -/
theorem transverse_second (p : Current U H a h c) (hp : reg a h c P)
    (hn : P.1 ≠ 0) (i : Fin 4) :
    weight P * dir (unit (some i)) (dir (unit (some i)) H) P +
      P.1 i * dir (unit (some i)) (dir (unit none) U) P =
      -D U H P - 8 * (P.1 i * dir (unit (some i)) H P) := by
  have he : (fun Q => weight Q * dir (unit (some i)) H Q) =ᶠ[𝓝 P]
      (fun Q => -(Q.1 i * D U H Q)) :=
    (near_off_axis hp hn).mono fun _ hq => transverse p hq.1 hq.2 i
  have hd : dir (unit (some i)) (fun Q => weight Q * dir (unit (some i)) H Q) P =
      -dir (unit (some i)) (fun Q => Q.1 i * D U H Q) P := by
    rw [dir, first, he.fderiv_eq, fderiv_fun_neg]
    rfl
  rw [dir_weighted (smooth_dir (p.smooth P hp) _), inner_unit,
    dir_coord_D (p.potential P hp.1 hn) (p.smooth P hp)] at hd
  linear_combination hd

/-- The horizontal projection of the vertical direction vanishes. Symmetry
then moves the vertical derivative to the inside. -/
theorem dir_radial (hu : ContDiffAt ℝ ∞ U P) :
    dir (unit none) (fun Q => dir (Q.1, 0) U Q) P = dir (P.1, 0) (dir (unit none) U) P := by
  let A : E →L[ℝ] E := (ContinuousLinearMap.inl ℝ X ℝ).comp (ContinuousLinearMap.fst ℝ X ℝ)
  have hf := ((smooth_fderiv hu).differentiableAt (by simp)).hasFDerivAt
  have he : HasFDerivAt (fun Q : E => dir (Q.1, 0) U Q) _ P := hf.clm_apply A.hasFDerivAt
  rw [dir_dir hu, dir, first, he.fderiv]
  change fderiv ℝ U P (0 : E) + second U P (unit none) (P.1, 0) = _
  rw [map_zero, zero_add]
  exact (contDiffAt_infty.mp hu 2).isSymmSndFDerivAt (by simp) _ _

theorem radial_sum (F : E → ℝ) (P : E) :
    dir (P.1, 0) F P = ∑ i : Fin 4, P.1 i * dir (unit (some i)) F P := by
  let L := (fderiv ℝ F P).comp (ContinuousLinearMap.inl ℝ X ℝ)
  have he := congrArg L ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr P.1)
  rw [map_sum] at he
  simp only [map_smul, smul_eq_mul, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply] at he
  exact he.symm

theorem vertical_second (p : Current U H a h c) (hp : reg a h c P) (hn : P.1 ≠ 0) :
    weight P * dir (unit none) (dir (unit none) H) P =
      ∑ i : Fin 4, P.1 i * dir (unit (some i)) (dir (unit none) U) P := by
  have he : (fun Q => weight Q * dir (unit none) H Q) =ᶠ[𝓝 P]
      (fun Q => dir (Q.1, 0) U Q) :=
    (near_off_axis hp hn).mono fun _ hq => vertical p hq.1 hq.2
  have hd : dir (unit none) (fun Q => weight Q * dir (unit none) H Q) P =
      dir (unit none) (fun Q => dir (Q.1, 0) U Q) P :=
    congrArg (fun L : E →L[ℝ] ℝ => L (unit none)) (he.fderiv_eq (𝕜 := ℝ))
  rw [dir_weighted (smooth_dir (p.smooth P hp) _), dir_radial (p.potential P hp.1 hn),
    radial_sum] at hd
  simpa [unit] using hd

/-- Contract the original transverse equations with the position vector. -/
theorem contraction (p : Current U H a h c) (hp : reg a h c P) (hn : P.1 ≠ 0) :
    2 * (∑ i : Fin 4, P.1 i * dir (unit (some i)) H P) = -D U H P := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))
  calc
    _ = ∑ i : Fin 4, P.1 i * (weight P * dir (unit (some i)) H P) := by
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold weight
      ring
    _ = ∑ i : Fin 4, (P.1 i) ^ 2 * (-D U H P) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [transverse p hp hn]
      ring
    _ = _ := by rw [← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq]

theorem off_axis (p : Current U H a h c) (hp : reg a h c P) (hn : P.1 ≠ 0) :
    (∑ i : Axis, dir (unit i) (dir (unit i) H) P) = 0 := by
  have hw : weight P ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))
  apply (mul_eq_zero.mp ?_).resolve_left hw
  calc
    _ = ∑ i : Fin 4, (weight P * dir (unit (some i)) (dir (unit (some i)) H) P +
        P.1 i * dir (unit (some i)) (dir (unit none) U) P) := by
      rw [Fintype.sum_option, mul_add, vertical_second p hp hn, Finset.sum_add_distrib,
        Finset.mul_sum, add_comm]
    _ = ∑ i : Fin 4, (-D U H P - 8 * (P.1 i * dir (unit (some i)) H P)) :=
      Finset.sum_congr rfl fun i _ => transverse_second p hp hn i
    _ = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum]
      linear_combination -4 * contraction p hp hn

end StokesAux

open StokesAux

theorem Current.harmonic {U H : E → ℝ} {a h c : ℝ} (p : Current U H a h c) :
    ∀ P, reg a h c P → Trace H P 0 := by
  intro P hp
  have hh := p.smooth P hp
  apply (trace_dir hh).mpr
  by_cases hx : P.1 = 0
  · -- Approach a regular axis point from positive transverse displacements.
    let F (i : Axis) := dir (unit i) (dir (unit i) H)
    have ht : Tendsto (line P (some 0)) (𝓝[>] (0 : ℝ)) (𝓝 P) :=
      ((line_cont P (some 0)).tendsto' 0 P (line_zero P (some 0))).mono_left nhdsWithin_le_nhds
    have hl : Tendsto (fun t => ∑ i, F i (line P (some 0) t))
        (𝓝[>] (0 : ℝ)) (𝓝 (∑ i, F i P)) :=
      tendsto_finsetSum (f := fun i t => F i (line P (some 0) t)) Finset.univ fun i _ =>
        (smooth_dir (smooth_dir hh (unit i)) (unit i)).continuousAt.tendsto.comp ht
    refine tendsto_nhds_unique_of_eventuallyEq hl tendsto_const_nhds ?_
    filter_upwards [ht.eventually ((reg_open a h c).eventually_mem hp),
      self_mem_nhdsWithin] with t hreg hpos
    have ht0 : (0 : ℝ) < t := hpos
    have hn : (line P (some 0) t).1 ≠ 0 := by
      simp [line, unit, hx, ht0.ne']
    exact off_axis p hreg hn
  · exact off_axis p hp hx

end Nobili
