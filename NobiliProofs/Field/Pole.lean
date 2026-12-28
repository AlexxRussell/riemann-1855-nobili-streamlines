module

public import NobiliProofs.Field.Reflection
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Removing the point singularity

The regular part W is a smooth function of squared radius and height.
The calculation here uses only its first derivative in squared radius.
-/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili.GreenPotential

variable {u W : M → ℝ} {a h c r z δ : ℝ}

def mass (a h : ℝ) : ℝ := if a = h then 2 else 1

def singular (a h r z : ℝ) : ℝ :=
  mass a h * (1 + (z-a) / Real.sqrt (r^2+(z-a)^2))

def density (W : M → ℝ) (a h : ℝ) (p : M) : ℝ :=
  mass a h / ((p.1 + (p.2-a)^2) * Real.sqrt (p.1 + (p.2-a)^2)) - 2 * dr W p

structure Remainder (u W : M → ℝ) (δ a h c : ℝ) : Prop where
  radius : 0 < δ
  inside : c = 0 ∨ δ < c
  smooth : ∀ t z : ℝ, 0 ≤ t → t ≤ δ^2 → 0 ≤ z → z ≤ h → ContDiffAt ℝ ∞ W (t,z)
  exact : ∀ r z : ℝ, 0 < r → r < δ → 0 ≤ z → z ≤ h →
    u (r,z) = mass a h / Real.sqrt (r^2+(z-a)^2) + W (r^2,z)

theorem expansion (p : GreenPotential u a h c) :
    ∃ δ W, Remainder u W δ a h c := by
  obtain ⟨δ,hd,hw,W,hW,he⟩ := p.pole
  exact ⟨δ,W,hd,hw,hW,he⟩

theorem Remainder.narrow (e : Remainder u W δ a h c) (hδ : r < δ) :
    c = 0 ∨ r < c := e.inside.imp_right (lt_trans hδ)

theorem Remainder.bound (e : Remainder u W δ a h c) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t z, 0 ≤ t → t ≤ δ^2 → 0 ≤ z → z ≤ h → |dr W (t,z)| ≤ B := by
  have hc : ContinuousOn (dr W) (Icc 0 (δ^2) ×ˢ Icc 0 h) := by
    intro x hx
    exact (radial (e.smooth x.1 x.2 hx.1.1 hx.1.2 hx.2.1 hx.2.2)).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max B 1,le_max_right ..,?_⟩
  intro t z ht ht' hz hz'
  rw [← Real.norm_eq_abs]
  exact (hB (t,z) ⟨⟨ht,ht'⟩,hz,hz'⟩).trans (le_max_left ..)

theorem pole_dr (a h z : ℝ) (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => mass a h / Real.sqrt (x^2+(z-a)^2))
      (-r * (mass a h / ((r^2+(z-a)^2) * Real.sqrt (r^2+(z-a)^2)))) r := by
  have hS : 0 < r^2+(z-a)^2 := by positivity
  have hd : HasDerivAt (fun x : ℝ => x^2+(z-a)^2) (2*r) r := by
    simpa using (((hasDerivAt_id' r).fun_pow 2).add_const ((z-a)^2))
  have hR := Real.sqrt_pos.mpr hS
  have hg := (hasDerivAt_const r (mass a h)).div (hd.sqrt hS.ne') hR.ne'
  refine hg.congr_deriv ?_
  rw [Real.sq_sqrt hS.le]
  field_simp
  ring

theorem singular_dz (a h z : ℝ) (hr : 0 < r) :
    HasDerivAt (singular a h r)
      (r^2 * (mass a h / ((r^2+(z-a)^2) * Real.sqrt (r^2+(z-a)^2)))) z := by
  have hS : 0 < r^2+(z-a)^2 := by positivity
  have h₁ := (hasDerivAt_id' z).sub_const a
  have hd : HasDerivAt (fun t : ℝ => r^2+(t-a)^2) (2*(z-a)) z := by
    simpa using (((h₁.fun_pow 2)).const_add (r^2))
  have hR := Real.sqrt_pos.mpr hS
  have hg := ((h₁.div (hd.sqrt hS.ne') hR.ne').const_add 1).const_mul (mass a h)
  unfold singular
  refine hg.congr_deriv ?_
  rw [Real.sq_sqrt hS.le]
  field_simp
  linear_combination mass a h * (Real.sq_sqrt hS.le)

theorem Remainder.flux (e : Remainder u W δ a h c) (p : GreenPotential u a h c)
    (hr : 0 < r) (hδ : r < δ) (hz : 0 ≤ z) (ht : z ≤ h) :
    dr u (r,z) = -r * density W a h (r^2,z) := by
  have he : (fun x => u (x,z)) =ᶠ[𝓝 r]
      fun x => mass a h / Real.sqrt (x^2 + (z-a)^2) + W (x^2,z) := by
    filter_upwards [lt_mem_nhds hr,gt_mem_nhds hδ] with x hx hx' using e.exact x z hx hx' hz ht
  have hp := p.regular r z hr (weak_side (e.narrow hδ)) (by rwa [abs_of_nonneg hz])
  have hw := e.smooth (r^2) z (sq_nonneg _) (by nlinarith) hz ht
  have hx : HasDerivAt (fun x : ℝ => x^2) (2*r) r := by
    simpa using ((hasDerivAt_id' r).fun_pow 2)
  have hd := (pole_dr a h z hr).add ((along_r hw).comp (h := fun x : ℝ => x^2) r hx)
  have he' := (along_r hp).unique (hd.congr_of_eventuallyEq he)
  rw [he']
  unfold density
  ring

theorem Remainder.smooth_density (e : Remainder u W δ a h c) (ha : 0 < a)
    (hz : a < z) (ht : z ≤ h) :
    ContDiffAt ℝ ∞ (density W a h) (0,z) := by
  have hs : 0 < (0:ℝ) + (z-a)^2 := by have := sub_pos.mpr hz; positivity
  have hf : ContDiffAt ℝ ∞ (fun p : M => p.1 + (p.2-a)^2) (0,z) := by fun_prop
  have hw := e.smooth 0 z le_rfl (sq_nonneg _) (ha.trans hz).le ht
  exact (contDiffAt_const.div (hf.mul (hf.sqrt hs.ne'))
    (mul_pos hs (Real.sqrt_pos.mpr hs)).ne').sub (contDiffAt_const.mul (radial hw))

end Nobili.GreenPotential
