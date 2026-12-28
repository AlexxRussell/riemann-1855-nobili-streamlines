module

public import NobiliProofs.Field.Data
public import NobiliProofs.Field.Calculus

@[expose] public section

/-!
# The normalized primitive and its interior derivatives

Integrate upward to the insulating surface. Differentiating in radius
integrates the Laplace equation, leaving just the two vertical fluxes.
-/

open Filter Topology Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace Nobili.GreenPotential

variable {u v : M → ℝ} {a h c r z : ℝ}

theorem radial {p : M} (hv : ContDiffAt ℝ ∞ v p) : ContDiffAt ℝ ∞ (dr v) p :=
  (hv.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem vertical {p : M} (hv : ContDiffAt ℝ ∞ v p) : ContDiffAt ℝ ∞ (dz v) p :=
  (hv.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem along_r (hv : ContDiffAt ℝ ∞ v (r,z)) :
    HasDerivAt (fun x => v (x,z)) (dr v (r,z)) r :=
  (hv.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).prodMk (hasDerivAt_const r z))

theorem along_z (hv : ContDiffAt ℝ ∞ v (r,z)) :
    HasDerivAt (fun x => v (r,x)) (dz v (r,z)) z :=
  (hv.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z r).prodMk (hasDerivAt_id' z))

theorem band {t : ℝ} (hz : |z| ≤ h) (ht : t ∈ Icc z h) : |t| ≤ h :=
  abs_le.mpr ⟨(abs_le.mp hz).1.trans ht.1,ht.2⟩

theorem weak_side (hs : c = 0 ∨ r < c) : c = 0 ∨ r ≤ c := hs.imp_right le_of_lt

def flux (u : M → ℝ) (p : M) : ℝ := p.1 * dr u p

theorem smooth_flux (p : GreenPotential u a h c) (hr : 0 < r) (hw : c = 0 ∨ r ≤ c)
    (hz : |z| ≤ h) : ContDiffAt ℝ ∞ (flux u) (r,z) :=
  contDiffAt_fst.mul (radial (p.regular _ _ hr hw hz))

theorem raw_smooth (p : GreenPotential u a h c) (hr : 0 < r) (hw : c = 0 ∨ r ≤ c)
    (hz : |z| ≤ h) : ContDiffAt ℝ ∞ (raw u h) (r,z) :=
  contDiffAt_const.add (Column.variable_lower (g := flux u) (le_abs_self z |>.trans hz)
    (fun _ ht => p.smooth_flux hr hw (band hz ht)))

theorem column_int (p : GreenPotential u a h c) (hr : 0 < r) (hw : c = 0 ∨ r ≤ c)
    {l b : ℝ} (hl : |l| ≤ h) (hb : |b| ≤ h) :
    IntervalIntegrable (fun t => r * dr u (r,t)) volume l b := by
  apply ContinuousOn.intervalIntegrable
  apply Column.section_cont (g := flux u)
  intro t ht
  have hb' : t ∈ Icc (-h) h :=
    ordConnected_Icc.uIcc_subset (abs_le.mp hl) (abs_le.mp hb) ht
  exact (p.smooth_flux hr hw (abs_le.mpr hb')).continuousAt

theorem raw_dz (p : GreenPotential u a h c) (hr : 0 < r) (hw : c = 0 ∨ r < c)
    (hz : |z| < h) : dz (raw u h) (r,z) = -r * dr u (r,z) := by
  have h₀ : 0 < h := p.height.trans_le p.top
  have hi := p.column_int hr (weak_side hw) hz.le (show |h| ≤ h by simp [abs_of_pos h₀])
  have hc : ∀ t ∈ Ioo (-h) h, ContinuousAt (fun w => r * dr u (r,w)) t :=
    fun t ht => (along_z (p.smooth_flux hr (weak_side hw) (abs_lt.mpr ht).le)).continuousAt
  have he := intervalIntegral.integral_hasDerivAt_left hi
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hc z (abs_lt.mp hz)) (hc z (abs_lt.mp hz))
  rw [neg_mul]
  exact (along_z (p.raw_smooth hr (weak_side hw) hz.le)).unique (he.const_add 2)

theorem height_slice (p : GreenPotential u a h c) (hr : 0 < r)
    (hw : c = 0 ∨ r < c) (hz : |z| < h) :
    HasDerivAt (fun x => ∫ t in z..h, flux u (x,t)) (∫ t in z..h, dr (flux u) (r,t)) r := by
  have hs : ∀ t ∈ uIcc z h, ContDiffAt ℝ 1 (flux u) (r,t) := by
    rw [uIcc_of_le ((le_abs_self z).trans hz.le)]
    exact fun t ht => (p.smooth_flux hr (weak_side hw) (band hz.le ht)).of_le (by simp)
  have hd := (Column.fixed_deriv hs).hasDerivAt
  have hi := Column.section_cont (fun t ht => Column.part_cont (hs t ht))
  rw [ContinuousLinearMap.intervalIntegral_apply hi.intervalIntegrable] at hd
  exact hd

theorem raw_dr (p : GreenPotential u a h c) (hr : 0 < r) (hw : c = 0 ∨ r < c)
    (hz : |z| < h) : dr (raw u h) (r,z) = r * dz u (r,z) := by
  have hu (t : ℝ) (ht : t ∈ Icc z h) := p.regular r t hr (weak_side hw) (band hz.le ht)
  have hl := (le_abs_self z).trans hz.le
  have hint : IntervalIntegrable (fun t => dr (flux u) (r,t)) volume z h := by
    apply ContinuousOn.intervalIntegrable_of_Icc hl
    exact fun t ht => (along_z (radial (p.smooth_flux hr (weak_side hw)
      (band hz.le ht)))).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun t => -r * dz u (r,t)) (Icc z h) := by
    intro t ht
    exact ((along_z (vertical (hu t ht))).const_mul (-r)).continuousAt.continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ Ioo z h) :
      HasDerivAt (fun s => -r * dz u (r,s)) (dr (flux u) (r,t)) t := by
    have ht' := Ioo_subset_Icc_self ht
    have hp := hu t ht'
    have h1 := (along_r (p.smooth_flux hr (weak_side hw) (band hz.le ht'))).unique
      ((hasDerivAt_id' r).mul (along_r (radial hp)))
    have hm := p.laplace r t hr hw (abs_lt.mpr ⟨(abs_lt.mp hz).1.trans ht.1,ht.2⟩)
    have he : dr (flux u) (r,t) = -r * dz (dz u) (r,t) := by
      rw [h1]
      field_simp at hm
      linarith
    rw [he]
    exact (along_z (vertical hp)).const_mul (-r)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl hc hd hint
  have hq : dr (raw u h) (r,z) = ∫ t in z..h, dr (flux u) (r,t) :=
    (along_r (p.raw_smooth hr (weak_side hw) hz.le)).unique ((p.height_slice hr hw hz).const_add 2)
  rw [hq,hi,p.surface _ hr hw]
  ring

theorem interior {P : M} (hi : liquid h c P) :
    normalized u h c =ᶠ[𝓝 P] raw u h := by
  filter_upwards [(liquid_open h c).eventually_mem hi] with q hq
  exact ite_eq_left hq.2

end Nobili.GreenPotential
