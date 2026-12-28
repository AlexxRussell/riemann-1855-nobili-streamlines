module

public import NobiliProofs.Nobili.Comparison
public import NobiliProofs.Nobili.Estimates
public import NobiliProofs.Nobili.Escape
public import NobiliProofs.Nobili.Dilation

@[expose] public section

/-!
# Curvature and first variations

The bilinear form below is the Hessian of the reciprocal square root
multiplied by a positive scalar. All its inequalities are obtained here
from the global two-point comparison.
-/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili

variable {H : E → ℝ} {a h c d : ℝ} {P : E}

def form (H : E → ℝ) (P U V : E) : ℝ :=
  3 * first H P U * first H P V - 2 * H P * second H P U V

def SmoothOn (H : E → ℝ) (a h c : ℝ) : Prop :=
  ∀ P, reg a h c P → ContDiffAt ℝ ∞ H P

theorem Profile.regular (p : Profile H a h c) (hs : SmoothOn H a h c) :
    RegularField H {P | reg a h c P} :=
  fun X hx => ⟨hs X hx, p.harmonic X hx⟩

theorem fields (p : Profile H a h c) (hs : SmoothOn H a h c) (d : ℝ) :
    RegularField (field d H) {P | reg a h c P} ∧
    RegularField (secondField d H) {P | reg a h c P} := by
  have ha : RegularField (field d H) {P | reg a h c P} :=
    regular_dilation (reg_open a h c) (p.regular hs) d 2
  exact ⟨ha, regular_dilation (reg_open a h c) ha d 3⟩

theorem Jet.at_zero {f : ℝ → ℝ} {b c : ℝ} (hj : Jet f b c) :
    HasDerivAt f b 0 := by
  obtain ⟨g,hg,hb,_⟩ := hj
  exact hb ▸ hg.self_of_nhds

theorem form_nonneg (p : Profile H a h c) (hs : SmoothOn H a h c)
    (hr : reg a h c P) (U : E) : 0 ≤ form H P U U := by
  have hj := path_jet (hs P hr) U
  have h₀ : 0 < H (path P U 0) := by simpa using p.pos P hr
  obtain ⟨x,y,hf,hq⟩ := hj.power h₀
  have hx := hf.at_zero.unique ((hj.at_zero.sqrt h₀.ne').inv (Real.sqrt_pos.mpr h₀).ne')
  have hy : 0 ≤ y := by
    apply value_second_nonnegative (V := U) (b := x) p hr
    apply hf.congr
    have hev : ∀ᶠ t in 𝓝 0, reg a h c (path P U t) :=
      (path_cont P U).continuousAt.eventually ((reg_open a h c).eventually_mem
        (by simpa using hr))
    exact hev.mono (fun _ hw => (value_reg H hw).symm)
  have hn := power_discriminant (Real.sqrt_pos.mpr h₀) hx hq hy
  rw [Real.sq_sqrt h₀.le, path_zero] at hn
  simpa only [form, sq, mul_assoc] using hn

theorem form_cauchy (p : Profile H a h c) (hs : SmoothOn H a h c)
    (hr : reg a h c P) (U V : E) : form H P U V ^ 2 ≤ form H P U U * form H P V V := by
  have he := ((hs P hr).isSymmSndFDerivAt (by simp)).eq V U
  apply polar_bound
  intro t
  refine (form_nonneg p hs hr (t • U + V)).trans_eq ?_
  simp only [form, first, second, map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul, he]
  ring

theorem field_first (p : Profile H a h c) (hs : SmoothOn H a h c)
    (hr : reg a h c P) (d : ℝ) (U : E) :
    first (field d H) P U = second H P U (ray d P) + 3 * first H P U := by
  have hd := (hs P hr).differentiableAt (by simp)
  have he : DifferentiableAt ℝ (expand d H) P := by
    have hx := regular_dilation (reg_open a h c) (p.regular hs) d 0
    simpa only [zero_mul,add_zero] using (hx P hr).1.differentiableAt (by simp)
  have heq := first_expand (hs P hr) d U
  unfold first at heq
  unfold first field
  rw [fderiv_fun_add he (hd.const_mul 2), fderiv_const_mul hd,
    add_apply, smul_apply, smul_eq_mul, heq]
  ring

theorem form_ray (p : Profile H a h c) (hs : SmoothOn H a h c)
    (hr : reg a h c P) (d : ℝ) :
    form H P (ray d P) (ray d P) = 3 * field d H P ^ 2 - 2 * H P * secondField d H P := by
  unfold secondField expand
  rw [field_first p hs hr]
  unfold form field expand
  ring

theorem ray_nonneg (p : Profile H a h c) (hs : SmoothOn H a h c)
    (hr : reg a h c P) (d : ℝ) :
    0 ≤ 3 * field d H P ^ 2 - 2 * H P * secondField d H P :=
  (form_nonneg p hs hr _).trans_eq (form_ray p hs hr d)

theorem form_mixed (p : Profile H a h c) (hs : SmoothOn H a h c)
    (hr : reg a h c P) (d : ℝ) (U : E) :
    (3 * first H P U * field d H P - 2 * H P * first (field d H) P U) ^ 2 ≤
      form H P U U * (3 * field d H P ^ 2 - 2 * H P * secondField d H P) := by
  have he : form H P U (ray d P) =
      3 * first H P U * field d H P - 2 * H P * first (field d H) P U := by
    rw [field_first p hs hr]
    unfold form field expand
    ring
  rw [← he, ← form_ray p hs hr]
  exact form_cauchy p hs hr _ _

end Nobili
