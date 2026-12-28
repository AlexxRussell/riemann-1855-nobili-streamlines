module

public import NobiliProofs.Nobili.Propagation

@[expose] public section

/-!
# Every stationary meridian line with nonzero radial velocity bends strictly

This proof uses ordinary one-variable jets of the stream function.
There is no nondegeneracy assumption on its gradient.
-/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili

variable {H : E → ℝ} {a h c d : ℝ} {P : E}

theorem Jet.unique {f : ℝ → ℝ} {b c u v : ℝ} (hf : Jet f b c) (hg : Jet f u v) :
    b = u ∧ c = v := by
  have h₁ := hf.touch hg rfl (Eventually.of_forall fun _ => le_rfl)
  have h₂ := hg.touch hf rfl (Eventually.of_forall fun _ => le_rfl)
  exact ⟨h₁.1, le_antisymm h₁.2 h₂.2⟩

theorem scaled_jet (p : Profile H a h c) (hs : SmoothOn H a h c)
    (hr : reg a h c P) (d : ℝ) :
    Jet (scaled H P (ray d P)) (field d H P) (secondField d H P - 2 * field d H P) := by
  let V := ray d P
  refine ⟨fun t => (1+t)*field d H (path P V t), ?_, by simp, ?_⟩
  · have hreg : ∀ᶠ t in 𝓝 0, reg a h c (path P V t) :=
      (path_cont P V).continuousAt.eventually ((reg_open a h c).eventually_mem
        (by simpa using hr))
    exact hreg.mono fun _ ht => scaled_deriv ((hs _ ht).differentiableAt (by simp))
  · have ha : DifferentiableAt ℝ (field d H) (path P V 0) := by
      rw [path_zero]
      exact ((fields p hs d).1 P hr).1.differentiableAt (by simp)
    refine (((hasDerivAt_id' (0:ℝ)).const_add 1).mul (path_diff ha)).congr_deriv ?_
    simp only [path_zero, add_zero, one_mul, secondField, expand, V]
    ring

theorem ray_jet (p : Profile H a h c) (hs : SmoothOn H a h c)
    (hr : reg a h c P) (d : ℝ) :
    Jet (rayStream H d P) (-2 * ‖P.1‖^2 * field d H P)
      (-2 * ‖P.1‖^2 * (secondField d H P - 2 * field d H P)) := by
  have hj := (Jet.const 2).add ((scaled_jet p hs hr d).scale (-2 * ‖P.1‖^2))
  rw [zero_add,zero_add] at hj
  apply hj.congr
  apply Eventually.of_forall
  intro t
  have hh : (path P (ray d P) t).1 = (1+t) • P.1 := by simp [path, ray, add_smul]
  unfold rayStream stream scaled
  rw [hh, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem strict_curvature (H : E → ℝ) (a h c : ℝ) (p : Profile H a h c)
    (hs : ∀ P, reg a h c P → ContDiffAt ℝ ∞ H P)
    (P : E) (hr : reg a h c P) (hp : P.1 ≠ 0)
    (d K : ℝ) (hj : Jet (rayStream H d P) 0 K) : 0 < K := by
  obtain ⟨he,hk⟩ := (ray_jet p hs hr d).unique hj
  have hm : 0 < ‖P.1‖ := norm_pos_iff.mpr hp
  have hn : -2 * ‖P.1‖^2 < 0 := by exact mul_neg_of_neg_of_pos (by norm_num) (by positivity)
  have ha : field d H P = 0 := (mul_eq_zero.mp he).resolve_left hn.ne
  have hq := ray_nonneg p hs hr d
  rw [ha, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, zero_sub, neg_nonneg] at hq
  have hb : secondField d H P < 0 := by
    have hle := nonpos_of_mul_nonpos_right hq (by have := p.pos P hr; positivity : 0 < 2 * H P)
    exact lt_of_le_of_ne hle (no_double_zero p hs hr hp d ha)
  rw [← hk,ha,mul_zero,sub_zero]
  exact mul_pos_of_neg_of_neg hn hb

end Nobili
