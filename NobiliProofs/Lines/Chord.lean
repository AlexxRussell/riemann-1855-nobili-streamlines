module

public import NobiliProofs.Lines.Axis

@[expose] public section

/-!
# From one midpoint estimate to order on the plate

A continuous function on a compact interval which is midpoint convex
lies below the chord. For an interior maximum of the discrepancy, reflect
the nearer endpoint across that maximum. The midpoint bound halves the
maximum, so the discrepancy cannot be positive.
-/

open Filter Topology Set
noncomputable section
namespace Nobili
namespace Plate

variable {R r x y a h c : ℝ} {f : ℝ → ℝ} {H : E → ℝ} {u v q : M → ℝ}

theorem chord (hR : 0 < R) (hf : ContinuousOn f (Icc 0 R)) (h0 : f 0 = 0)
    (hmid : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, f ((x+y)/2) ≤ (f x + f y)/2)
    (hr : r ∈ Icc 0 R) : f r ≤ r * (f R/R) := by
  let g := fun t => f t - t*(f R/R)
  have hg : ContinuousOn g (Icc 0 R) :=
    hf.sub (continuousOn_id.mul continuousOn_const)
  have hleft : g 0 = 0 := by simp [g,h0]
  have hright : g R = 0 := by
    dsimp [g]
    field_simp
    ring
  have hm : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, g ((x+y)/2) ≤ (g x + g y)/2 := by
    intro x hx y hy
    dsimp only [g]
    linarith only [hmid x hx y hy]
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨_,hr⟩ hg
  have hb : g t ≤ 0 := by
    rcases le_total (2*t) R with h₁|h₁
    · have hk : 2*t ∈ Icc 0 R := ⟨mul_nonneg (by norm_num) ht.1,h₁⟩
      have hv := hm 0 (left_mem_Icc.mpr hR.le) _ hk
      rw [show (0+2*t)/2 = t by ring,hleft] at hv
      linarith only [hv,show g (2*t) ≤ g t from hmax hk]
    · have hk : 2*t-R ∈ Icc 0 R := ⟨sub_nonneg.mpr h₁,by linarith only [ht.2]⟩
      have hv := hm _ hk R (right_mem_Icc.mpr hR.le)
      rw [show (2*t-R+R)/2 = t by ring,hright] at hv
      linarith only [hv,show g (2*t-R) ≤ g t from hmax hk]
  exact sub_nonpos.mp (show g r ≤ 0 from (hmax hr).trans hb)

def scale (s : ℝ) : ℝ := (Real.sqrt ((2-s)/2))⁻¹

theorem scale_mono (hxy : x < y) (hy : y < 2) : scale x < scale y := by
  have ht : 0 < (2-y)/2 := by linarith only [hy]
  have he : (2-y)/2 < (2-x)/2 := by linarith only [hxy]
  exact (inv_lt_inv₀ (Real.sqrt_pos.mpr (ht.trans he)) (Real.sqrt_pos.mpr ht)).mpr
    (Real.sqrt_lt_sqrt ht.le he)

def fund (v : M → ℝ) (r : ℝ) : ℝ := r * scale (plateValue v r)

theorem fund_cont (p : StokesStream u v a h c) (hw : c = 0 ∨ R < c) :
    ContinuousOn (fund v) (Icc 0 R) := by
  have ht : ContinuousOn (plateValue v) (Icc 0 R) :=
    p.plate_cont.mono Icc_subset_Ici_self
  have he : ∀ x ∈ Icc 0 R, Real.sqrt ((2-plateValue v x)/2) ≠ 0 := by
    intro x hx
    apply ne_of_gt
    apply Real.sqrt_pos.mpr
    rcases hx.1.eq_or_lt with he|he
    · subst x
      rw [plate_zero]
      norm_num
    · rw [plate_eq v he]
      have hm := (p.range (p.plate he (inside_left hx.2 hw))).2
      linarith only [hm]
  exact continuousOn_id.mul
    ((((continuousOn_const.sub ht).div_const 2).sqrt).inv₀ he)

theorem embed_body (p : StokesStream u v a h c) (hx : x ∈ Icc 0 R)
    (hw : c = 0 ∨ R < c) : body a h c (embed (x,0)) := by
  rcases hx.1.eq_or_lt with he|he
  · subst x
    exact Or.inl ⟨by simp,by simpa using p.height.le⟩
  · exact Or.inr ⟨embed_inside (p.plate he (inside_left hx.2 hw)),
      fun j => embed_nonzero (p := (x,0)) he j.1⟩

theorem fund_value (p : StokesStream u v a h c) (e : AxisExtension v q a h)
    (hx : x ∈ Icc 0 R) (hw : c = 0 ∨ R < c) :
    fund v x = value (liftQ q) a (embed (x,0)) := by
  rcases hx.1.eq_or_lt with he|he
  · subst x
    have hs : seg a (embed (0,0)) := ⟨by simp,by simpa using p.height.le⟩
    rw [value_seg _ hs]
    simp [fund]
  · have hl := p.plate he (inside_left hx.2 hw)
    have hr : reg a h c (embed (x,0)) :=
      ⟨embed_inside hl,fun j => embed_nonzero (p := (x,0)) he j.1⟩
    have hr' : ‖(embed (x,0)).1‖ = x := embed_radius he
    have hg : (2-v (x,0))/2 = x^2 * liftQ q (embed (x,0)) := by
      rw [(e.restrict (p := (x,0)) he).self_of_nhds, Function.comp_apply,stream,hr']
      ring
    rw [value_reg _ hr]
    unfold fund scale cost
    rw [plate_eq v he,hg,Real.sqrt_mul (sq_nonneg x),Real.sqrt_sq he.le,
        mul_inv_rev, mul_comm _ x⁻¹,← mul_assoc, mul_inv_cancel₀ he.ne',one_mul]

theorem embed_mid (x y : ℝ) :
    mid (embed (x,0)) (embed (y,0)) = embed ((x+y)/2,0) := by
  have he : (((x+y)/2,0) : M) = (2:ℝ)⁻¹ • (((x,0) : M) + (y,0)) := by
    ext <;> simp [div_eq_mul_inv,mul_comm]
  rw [he,map_smul,map_add]
  rfl

theorem weak (p : StokesStream u v a h c) (hr : 0 < r)
    (hle : r ≤ R) (hw : c = 0 ∨ R < c) : v (r,0) ≤ v (R,0) := by
  have hR := hr.trans_le hle
  obtain ⟨q,e⟩ := p.axis
  have hmid : ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R,
      fund v ((x+y)/2) ≤ (fund v x + fund v y)/2 := by
    intro x hx y hy
    have hz : (x+y)/2 ∈ Icc 0 R :=
      ⟨by linarith only [hx.1,hy.1],by linarith only [hx.2,hy.2]⟩
    rw [fund_value p e hz hw,fund_value p e hx hw,fund_value p e hy hw,← embed_mid]
    exact midpoint_bound (p.current e).profile (embed_body p hx hw) (embed_body p hy hw)
  have hb := chord hR (fund_cont p hw) (by simp [fund]) hmid (show r ∈ Icc 0 R from ⟨hr.le,hle⟩)
  unfold fund at hb
  rw [plate_eq v hr,plate_eq v hR,mul_div_cancel_left₀ _ hR.ne'] at hb
  by_contra! hl
  exact (mul_lt_mul_of_pos_left
    (scale_mono hl (p.range (p.plate hr (inside_left hle hw))).2) hr).not_ge hb

end Plate
end Nobili
