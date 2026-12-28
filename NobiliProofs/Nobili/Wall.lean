module

public import NobiliProofs.Nobili.Current
public import NobiliProofs.Nobili.Barrier
public import NobiliProofs.Nobili.Jets

@[expose] public section

/-! # A barrier for the punctured cylinder

The inverse squared radius has trace zero in four horizontal dimensions.
The additional polynomial controls infinity and has strictly negative trace.
-/

open Filter Topology
noncomputable section
namespace Nobili

variable {P : E}

theorem radius_line_sq (P : E) (i : Fin 4) (t : ℝ) :
    ‖(line P (some i) t).1‖ ^ 2 = ‖P.1‖ ^ 2 + 2 * P.1 i * t + t^2 := by
  simp [line, unit, norm_add_sq_real, real_inner_smul_right,
    EuclideanSpace.inner_single_right, norm_smul]
  ring

private theorem quad_deriv (u z t : ℝ) :
    HasDerivAt (fun t => u + 2 * z * t + t ^ 2) (2 * (z+t)) t := by
  have ht := hasDerivAt_id' t
  apply (((ht.const_mul (2 * z)).const_add u).fun_add (ht.fun_pow 2)).congr_deriv
  ring

private theorem inv_jet {u : ℝ} (hu : 0 < u) (z : ℝ) :
    Jet (fun t => 1 / (u + 2 * z * t + t ^ 2))
      (-2 * z / u^2) (-2 / u^2 + (8 / u^3) * z^2) := by
  let f := fun t => u + 2 * z * t + t ^ 2
  have he : f 0 = u := by simp [f]
  have hn : f 0 ≠ 0 := he ▸ hu.ne'
  refine ⟨fun t => -2 * (z+t) / f t ^ 2,?_,by simp only [he,add_zero],?_⟩
  · have hd : ∀ᶠ t in 𝓝 0, f t ≠ 0 := (quad_deriv u z 0).continuousAt.eventually_ne hn
    filter_upwards [hd] with t ht
    refine ((hasDerivAt_const t (1:ℝ)).fun_div (quad_deriv u z t) ht).congr_deriv ?_
    change (0 * f t - 1 * (2 * (z+t))) / (f t)^2 = _
    ring
  · have hd : HasDerivAt f (2 * (z+0)) 0 := quad_deriv u z 0
    have dn := ((hasDerivAt_id' (0:ℝ)).const_add z).const_mul (-2:ℝ)
    apply (dn.fun_div (hd.fun_pow 2) (pow_ne_zero 2 hn)).congr_deriv
    rw [he]
    norm_num
    field_simp
    ring

theorem trace_inverse (hp : P.1 ≠ 0) : Trace (fun Q => 1 / ‖Q.1‖ ^ 2) P 0 := by
  let u := ‖P.1‖ ^ 2
  have hu : 0 < u := sq_pos_of_pos (norm_pos_iff.mpr hp)
  refine ⟨fun i => i.elim 0 (fun j => -2 * P.1 j / u^2),
    fun i => i.elim 0 (fun j => -2 / u^2 + (8 / u^3) * P.1 j ^ 2), ?_, ?_⟩
  · intro i
    cases i with
    | none =>
      simp [line,unit]
      exact Jet.const _
    | some j =>
      simp_rw [radius_line_sq]
      exact inv_jet hu _
  · rw [Fintype.sum_option]
    change 0 + (∑ j, (-2 / u^2 + (8 / u^3) * P.1 j ^ 2)) = 0
    have he : ∑ j, P.1 j ^ 2 = u := (EuclideanSpace.real_norm_sq_eq P.1).symm
    rw [zero_add,Finset.sum_add_distrib,Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul,← Finset.mul_sum,he]
    norm_num
    field_simp
    ring

theorem trace_radius (P : E) : Trace (fun Q => ‖Q.1‖ ^ 2) P 8 := by
  refine ⟨fun i => i.elim 0 (fun j => 2 * P.1 j),
    fun i => i.elim 0 (fun _ => 2), ?_, ?_⟩
  · intro i
    cases i with
    | none => simpa [line, unit] using Jet.const (‖P.1‖ ^ 2)
    | some j =>
      simp_rw [radius_line_sq]
      refine ⟨fun t => 2 * (P.1 j + t),Eventually.of_forall (quad_deriv _ _),?_,?_⟩
      · simp
      · change HasDerivAt (fun t => 2 * (P.1 j + t)) (2:ℝ) 0
        simpa only [mul_one] using ((hasDerivAt_id' (0:ℝ)).const_add (P.1 j)).const_mul 2
  · rw [Fintype.sum_option]
    change 0 + (∑ _ : Fin 4, (2:ℝ)) = 8
    norm_num

private theorem trace_height (h : ℝ) (P : E) :
    Trace (fun Q => 1 + 5*h^2 - 5*Q.2^2) P (-10) := by
  refine ⟨fun i => i.elim (-10*P.2) (fun _ => 0),
    fun i => i.elim (-10) (fun _ => 0),?_,?_⟩
  · intro i
    cases i with
    | none =>
      simp [line,unit]
      refine ⟨fun t => -10 * (P.2 + t),Eventually.of_forall ?_,by simp,?_⟩
      · intro t
        have hh := ((hasDerivAt_id' t).const_add P.2).fun_pow 2
        apply ((hh.const_mul 5).const_sub (1 + 5 * h^2)).congr_deriv
        ring
      · simpa only [mul_one] using ((hasDerivAt_id' (0:ℝ)).const_add P.2).const_mul (-10)
    | some j =>
      simp [line,unit]
      exact Jet.const _
  · rw [Fintype.sum_option]
    simp

theorem trace_radialWall (hp : P.1 ≠ 0) (h : ℝ) : Trace (radialWall h) P (-2) := by
  have ht := ((trace_height h P).add (trace_radius P)).add (trace_inverse hp)
  have he : radialWall h = fun Q => (1+5*h^2-5*Q.2^2)+‖Q.1‖^2+1/‖Q.1‖^2 := by
    funext Q
    unfold radialWall
    ring
  rw [he]
  norm_num at ht ⊢
  exact ht

end Nobili
