module

public import NobiliProofs.Slab.Charges

@[expose] public section

/-! Each translated reciprocal distance satisfies the cylindrical Laplace equation. -/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili.Images

def kernel (t d : ℝ) : ℝ := 1 / Real.sqrt (t^2+d^2)
def first (t d : ℝ) : ℝ := -t / (t^2+d^2) * kernel t d
def second (t d : ℝ) : ℝ := (2*t^2-d^2) / (t^2+d^2)^2 * kernel t d
def atom (y : ℝ) (p : M) : ℝ := kernel p.1 (p.2-y)

variable {t d r z : ℝ} {p : M}

theorem sumsq_deriv (t d : ℝ) :
    HasDerivAt (fun u : ℝ => u^2+d^2) (2*t) t := by
  simpa using (((hasDerivAt_id' t).fun_pow 2).add_const (d^2))

theorem kernel_deriv (h : 0 < t^2+d^2) :
    HasDerivAt (fun u => kernel u d) (first t d) t := by
  have hr := Real.sqrt_pos_of_pos h
  have he := (hasDerivAt_const t (1:ℝ)).div ((sumsq_deriv t d).sqrt h.ne') hr.ne'
  refine he.congr_deriv ?_
  simp only [first,kernel,Real.sq_sqrt h.le]
  field_simp
  ring

theorem first_deriv (h : 0 < t^2+d^2) :
    HasDerivAt (fun u => first u d) (second t d) t := by
  have hd := (hasDerivAt_id' t).neg.div (sumsq_deriv t d) h.ne'
  refine (hd.mul (kernel_deriv h)).congr_deriv ?_
  change ((-1 * (t^2+d^2) - -t*(2*t))/(t^2+d^2)^2) * kernel t d +
    (-t / (t^2+d^2)) * first t d = second t d
  unfold first second
  field_simp
  ring

theorem kernel_comm (t d : ℝ) : kernel t d = kernel d t := by
  simp only [kernel,add_comm (t^2) (d^2)]

theorem atom_smooth (y : ℝ) (hr : 0 < p.1) :
    ContDiffAt ℝ ∞ (atom y) p := by
  have hs : ContDiffAt ℝ ∞ (fun x : M => x.1^2+(x.2-y)^2) p := by fun_prop
  have hh : 0 < p.1^2+(p.2-y)^2 := by positivity
  exact contDiffAt_const.div (hs.sqrt hh.ne') (Real.sqrt_pos_of_pos hh).ne'

theorem radial {f : M → ℝ} (hf : ContDiffAt ℝ ∞ f (r,z)) :
    HasDerivAt (fun x => f (x,z)) (dr f (r,z)) r :=
  (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).prodMk (hasDerivAt_const r z))

theorem vertical {f : M → ℝ} (hf : ContDiffAt ℝ ∞ f (r,z)) :
    HasDerivAt (fun x => f (r,x)) (dz f (r,z)) z :=
  (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z r).prodMk (hasDerivAt_id' z))

theorem atom_r (y z : ℝ) (hr : 0 < r) :
    dr (atom y) (r,z) = first r (z-y) :=
  (radial (atom_smooth y hr)).unique (kernel_deriv (show 0 < r^2+(z-y)^2 by positivity))

theorem atom_z (y z : ℝ) (hr : 0 < r) :
    dz (atom y) (r,z) = first (z-y) r := by
  have hd := kernel_deriv (show 0 < (z-y)^2+r^2 by positivity)
  have he := hd.comp z ((hasDerivAt_id' z).sub_const y)
  rw [mul_one] at he
  apply (vertical (atom_smooth y hr)).unique
  exact he.congr_of_eventuallyEq (Eventually.of_forall fun _ => kernel_comm _ _)

theorem atom_rr (y z : ℝ) (hr : 0 < r) :
    dr (dr (atom y)) (r,z) = second r (z-y) := by
  have hs : ContDiffAt ℝ ∞ (dr (atom y)) (r,z) :=
    ((atom_smooth y (p := (r,z)) hr).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  apply (radial hs).unique
  refine (first_deriv (show 0 < r^2+(z-y)^2 by positivity)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hr] with x hx using atom_r y z hx

theorem atom_zz (y z : ℝ) (hr : 0 < r) :
    dz (dz (atom y)) (r,z) = second (z-y) r := by
  have hs : ContDiffAt ℝ ∞ (dz (atom y)) (r,z) :=
    ((atom_smooth y (p := (r,z)) hr).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hd := first_deriv (show 0 < (z-y)^2+r^2 by positivity)
  have he := hd.comp z ((hasDerivAt_id' z).sub_const y)
  rw [mul_one] at he
  apply (vertical hs).unique
  exact he.congr_of_eventuallyEq (Eventually.of_forall fun x => atom_z y x hr)

def lap (f : M → ℝ) (p : M) : ℝ :=
  dr (dr f) p + dr f p / p.1 + dz (dz f) p

theorem atom_harmonic (y z : ℝ) (hr : 0 < r) :
    lap (atom y) (r,z) = 0 := by
  have hq : 0 < r^2+(z-y)^2 := by positivity
  simp only [lap,atom_rr y z hr,atom_zz y z hr,atom_r y z hr,second,first,
    add_comm ((z-y)^2) (r^2), kernel_comm (z-y) r]
  field_simp
  ring

end Nobili.Images
