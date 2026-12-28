module

public import NobiliProofs.Field.Derivatives
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# Differentiating circular averages

The smoothing and differentiation argument for a fixed column of
the potential also applies to the auxiliary angular coordinate.
-/

open Real Filter Topology Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace Nobili.Vessel

open GreenPotential

theorem fixed_line {F : M → ℝ} {x : ℝ} {d : ℝ → ℝ}
    (hf : ∀ t, ContDiffAt ℝ 1 F (x,t))
    (hd : ∀ t, HasDerivAt (fun a => F (a,t)) (d t) x) :
    HasDerivAt (fun a => ∫ t in (0:ℝ)..2*π, F (a,t))
      (∫ t in (0:ℝ)..2*π, d t) x := by
  have hs : ∀ t ∈ uIcc (0:ℝ) (2*π), ContDiffAt ℝ 1 F (x,t) := fun t _ => hf t
  have hh := (Column.fixed_deriv hs).hasDerivAt
  have hi := Column.section_cont (fun t ht => Column.part_cont (hs t ht))
  rw [ContinuousLinearMap.intervalIntegral_apply hi.intervalIntegrable] at hh
  refine hh.congr_deriv (intervalIntegral.integral_congr fun t _ => ?_)
  exact (Column.part_deriv (hf t)).hasDerivAt.unique (hd t)

theorem radial_smooth {G : M → ℝ} (hg : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (dr G) :=
  contDiff_iff_contDiffAt.mpr fun _ => GreenPotential.radial hg.contDiffAt

theorem vertical_smooth {G : M → ℝ} (hg : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (dz G) :=
  contDiff_iff_contDiffAt.mpr fun _ => vertical hg.contDiffAt

def circle (w : ℝ → ℝ) (G : M → ℝ) (p : M) :=
  ∫ t in (0:ℝ)..2*π, w t * G (p.1*cos t,p.2)

def average (G : M → ℝ) := circle (fun _ => 1) G

variable {G : M → ℝ} {w : ℝ → ℝ}

theorem circle_smooth (hw : ContDiff ℝ ∞ w) (hg : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (circle w G) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  apply Column.fixed (f := fun q : M × ℝ => w q.2 * G (q.1.1*cos q.2,q.1.2))
  intro t _
  fun_prop

theorem circle_x (hw : ContDiff ℝ ∞ w) (hg : ContDiff ℝ ∞ G) :
    dr (circle w G) = circle (fun t => w t * cos t) (dr G) := by
  funext ⟨r,z⟩
  apply (along_r (r := r) (z := z) (circle_smooth hw hg).contDiffAt).unique
  apply fixed_line (F := fun q => w q.2 * G (q.1 * cos q.2,z))
    (d := fun t => w t * cos t * dr G (r*cos t,z))
  · intro t
    apply ContDiffAt.of_le (n := ∞) _ (by simp)
    fun_prop
  · intro t
    have he := (along_r (r := r*cos t) (z := z) hg.contDiffAt).comp r
      ((hasDerivAt_id' r).mul_const (cos t))
    exact (he.const_mul (w t)).congr_deriv (by ring)

theorem circle_z (hw : ContDiff ℝ ∞ w) (hg : ContDiff ℝ ∞ G) :
    dz (circle w G) = circle w (dz G) := by
  funext ⟨r,z⟩
  apply (along_z (r := r) (z := z) (circle_smooth hw hg).contDiffAt).unique
  apply fixed_line (F := fun q => w q.2 * G (r * cos q.2,q.1))
    (d := fun t => w t * dz G (r*cos t,z))
  · intro t
    apply ContDiffAt.of_le (n := ∞) _ (by simp)
    fun_prop
  · intro t
    exact (along_z (r := r*cos t) (z := z) hg.contDiffAt).const_mul (w t)

theorem average_smooth (hg : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (average G) :=
  circle_smooth contDiff_const hg

theorem average_eq (G : M → ℝ) (r z : ℝ) :
    average G (r,z) = ∫ t in (0:ℝ)..2*π, G (r*cos t,z) := by
  simp [average,circle]

theorem average_x (hg : ContDiff ℝ ∞ G) (r z : ℝ) :
    dr (average G) (r,z) = ∫ t in (0:ℝ)..2*π, cos t * dr G (r*cos t,z) := by
  rw [average,circle_x contDiff_const hg]
  simp [circle]

theorem average_xx (hg : ContDiff ℝ ∞ G) (r z : ℝ) :
    dr (dr (average G)) (r,z) = ∫ t in (0:ℝ)..2*π, cos t ^ 2 * dr (dr G) (r*cos t,z) := by
  rw [average,circle_x contDiff_const hg,circle_x (by fun_prop) (radial_smooth hg)]
  simp [circle,sq]

theorem average_zz (hg : ContDiff ℝ ∞ G) (r z : ℝ) :
    dz (dz (average G)) (r,z) = ∫ t in (0:ℝ)..2*π, dz (dz G) (r*cos t,z) := by
  rw [average,circle_z contDiff_const hg,circle_z contDiff_const (vertical_smooth hg)]
  simp [circle]

end Nobili.Vessel
