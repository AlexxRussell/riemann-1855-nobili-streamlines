module

public import NobiliProofs.Lines.Unique
public import Mathlib.Topology.Order.LeftRight

@[expose] public section

/-!
# The two sides of the pole

Use a fixed height as a comparison level. The limits below the pole
and above it follow directly from the uniform source expansion.
-/

open Filter Topology Set
noncomputable section
namespace Nobili

variable {u v : M → ℝ} {a h c r z : ℝ}

theorem StokesStream.near_axis (p : StokesStream u v a h c) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ (c = 0 ∨ r < c) := by
  rcases p.wall.eq_or_lt with hc|hc
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact ⟨hr,Or.inl hc.symm⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc)]
      with r hr hr'
    exact ⟨hr,Or.inr hr'⟩

theorem StokesStream.centre_limit (p : StokesStream u v a h c)
    (hz : 0 ≤ z) (ht : z < h) (hne : z ≠ a) :
    Tendsto (fun r => v (r,z)) (𝓝[>] (0 : ℝ))
      (𝓝 ((if a = h then 2 else 1) * (1 + (z-a) / |z-a|))) := by
  obtain ⟨C,_,hc⟩ := p.source
  let f (r : ℝ) := (if a = h then (2:ℝ) else 1) *
    (1 + (z-a) / Real.sqrt (r^2 + (z-a)^2))
  have hf : ContinuousAt f 0 := by
    have dn : Real.sqrt ((0:ℝ)^2 + (z-a)^2) ≠ 0 := by
      rw [zero_pow (by decide : 2 ≠ 0),zero_add,Real.sqrt_sq_eq_abs]
      exact abs_ne_zero.mpr (sub_ne_zero.mpr hne)
    exact continuousAt_const.mul (continuousAt_const.add
      (continuousAt_const.div ((continuousAt_id.pow 2).add continuousAt_const).sqrt dn))
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), |v (r,z) - f r| ≤ C * r ^ 2 := by
    filter_upwards [p.near_axis] with r hr
    simpa only [f,abs_of_nonneg hz] using
      hc r z ⟨hr.1,by change |z| < h; rwa [abs_of_nonneg hz],hr.2⟩
  have ht₀ : Tendsto (fun r : ℝ => C * r^2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have he₀ : ContinuousAt (fun r : ℝ => C * r^2) 0 := by fun_prop
    simpa using he₀.continuousWithinAt (s := Ioi 0) |>.tendsto
  have h₁ := hf.continuousWithinAt (s := Ioi 0) |>.tendsto
  have hh : Tendsto (fun r => v (r,z)) (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using h₁.sub ht₀ : Tendsto (fun r => f r - C * r^2) _ _)
      (by simpa using h₁.add ht₀ : Tendsto (fun r => f r + C * r^2) _ _) ?_ ?_
    · filter_upwards [he] with r hr
      linarith only [(abs_le.mp hr).1]
    · filter_upwards [he] with r hr
      linarith only [(abs_le.mp hr).2]
  simpa only [f, zero_pow (by decide : 2 ≠ 0),zero_add,Real.sqrt_sq_eq_abs] using hh

theorem StokesStream.below_limit (p : StokesStream u v a h c)
    (hz : 0 ≤ z) (ha : z < a) :
    Tendsto (fun r => v (r,z)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hu : (z-a)/|z-a| = -1 := by
    rw [abs_of_neg (sub_neg.mpr ha),div_neg,div_self (sub_ne_zero.mpr ha.ne)]
  simpa only [hu,add_neg_cancel,mul_zero] using p.centre_limit hz (ha.trans_le p.top) ha.ne

theorem StokesStream.above_limit (p : StokesStream u v a h c)
    (ha : a < z) (ht : z < h) :
    Tendsto (fun r => v (r,z)) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
  have hu : (z-a)/|z-a| = 1 := by
    rw [abs_of_pos (sub_pos.mpr ha),div_self (sub_ne_zero.mpr ha.ne')]
  have hl := p.centre_limit (p.height.trans ha).le ht ha.ne'
  rw [hu,ite_eq_right (ha.trans ht).ne] at hl
  norm_num at hl
  exact hl

/-- The plate trace filled in by its limiting value at the origin. -/
def plateValue (v : M → ℝ) (r : ℝ) : ℝ := if r = 0 then 0 else v (r,0)

@[simp] theorem plate_zero (v : M → ℝ) : plateValue v 0 = 0 := ite_eq_left rfl

theorem plate_eq (v : M → ℝ) (hr : 0 < r) : plateValue v r = v (r,0) := ite_eq_right hr.ne'

theorem StokesStream.plate_cont (p : StokesStream u v a h c) :
    ContinuousOn (plateValue v) (Ici 0) := by
  intro r hr
  rcases (show 0 ≤ r from hr).eq_or_lt with hh|hh
  · subst r
    apply continuousWithinAt_Ioi_iff_Ici.mp
    rw [ContinuousWithinAt,plate_zero]
    apply (p.below_limit (z := 0) le_rfl p.height).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht using (plate_eq v ht).symm
  · have he : plateValue v =ᶠ[𝓝 r] fun t => v (t,0) := by
      filter_upwards [lt_mem_nhds hh] with t ht using plate_eq v ht
    have hc : ContinuousAt (fun t => v (t,0)) r :=
      (p.cont (r,0) hh).comp (f := fun t => (t,0)) (continuousAt_id.prodMk continuousAt_const)
    exact (hc.congr he.symm).continuousWithinAt

end Nobili
