module

public import NobiliProofs.Field.Pole

@[expose] public section

/-!
# Uniform estimate at the source

After the singular angular term is subtracted, differentiation along
a vertical segment leaves a bounded multiple of r². The top fixes the
constant of integration, including the doubled surface coefficient.
-/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili.GreenPotential

variable {u W : M → ℝ} {a h c r z δ B : ℝ}

theorem roof_bound (ha : a ≤ h) (hr : 0 < r) :
    |2 - singular a h r h| ≤ (1/(h-a)^2)*r^2 := by
  rcases ha.eq_or_lt with he|he
  · subst h
    simp [singular,mass]
  let d := h-a
  let R := Real.sqrt (r^2+d^2)
  have hd : 0 < d := sub_pos.mpr he
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have heq : R^2 = r^2 + d^2 := Real.sq_sqrt (by positivity)
  have hb : d ≤ R := by nlinarith
  have ha' : 2 - singular a h r h = r^2/(R*(R+d)) := by
    unfold singular mass
    rw [ite_eq_right he.ne]
    change 2 - 1 * (1 + d / R) = _
    field_simp
    nlinarith
  rw [ha',abs_of_pos (by positivity),div_mul_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hd _) (by change d^2 ≤ _; nlinarith)

theorem Remainder.vertical_error (e : Remainder u W δ a h c) (p : GreenPotential u a h c)
    (hr : 0 < r) (hδ : r < δ) (hz : 0 < z) (ht : z < h) :
    HasDerivAt (fun t => raw u h (r,t) - singular a h r t) (-2*r^2 * dr W (r^2,z)) z := by
  have hw := e.narrow hδ
  have hs : |z| < h := by rwa [abs_of_pos hz]
  have hd := along_z (p.raw_smooth hr (weak_side hw) hs.le)
  rw [p.raw_dz hr hw hs,e.flux p hr hδ hz.le ht.le] at hd
  have he := hd.sub (singular_dz a h z hr)
  refine he.congr_deriv ?_
  unfold density
  ring

theorem Remainder.close (e : Remainder u W δ a h c) (p : GreenPotential u a h c)
    (hB : 1 ≤ B) (hb : ∀ t s, 0 ≤ t → t ≤ δ^2 → 0 ≤ s → s ≤ h → |dr W (t,s)| ≤ B)
    (hr : 0 < r) (hδ : r < δ) (hz : 0 ≤ z) (ht : z < h) :
    |raw u h (r,z) - singular a h r z| ≤ (1/(h-a)^2 + 2*h*B)*r^2 := by
  let f (t : ℝ) := raw u h (r,t) - singular a h r t
  have hc : ContinuousOn f (Icc z h) := by
    intro s hs
    have hi : |s| ≤ h := by rw [abs_of_nonneg (hz.trans hs.1)]; exact hs.2
    exact ((along_z (p.raw_smooth hr (weak_side (e.narrow hδ)) hi)).sub
      (singular_dz a h s hr)).continuousAt.continuousWithinAt
  have hd (s : ℝ) (hs : s ∈ Ioo z h) : HasDerivAt f (-2*r^2 * dr W (r^2,s)) s :=
    e.vertical_error p hr hδ (hz.trans_lt hs.1) hs.2
  obtain ⟨s,hs,hq⟩ := exists_hasDerivAt_eq_slope f (fun t => -2*r^2*dr W (r^2,t)) ht hc hd
  have hdiff := (eq_div_iff (sub_pos.mpr ht).ne').mp hq
  have he : |f h - f z| ≤ 2*r^2*B*h := by
    rw [← hdiff,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_nonneg (sq_nonneg _),abs_of_pos (sub_pos.mpr ht)]
    have hm := hb (r^2) s (sq_nonneg _) (by nlinarith) (hz.trans hs.1.le) hs.2.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left hm (by positivity)) (sub_le_self h hz)
      (sub_nonneg.mpr ht.le) (mul_nonneg (by positivity) (zero_le_one.trans hB))
  have hf : |f h| ≤ (1/(h-a)^2)*r^2 := by
    unfold f
    rw [flat]
    exact roof_bound p.top hr
  calc
    |f z| = |f h - (f h - f z)| := by ring_nf
    _ ≤ |f h| + |f h - f z| := abs_sub ..
    _ ≤ (1/(h-a)^2)*r^2 + 2*r^2*B*h := add_le_add hf he
    _ = _ := by ring

theorem singular_bound (a h z : ℝ) (hr : 0 < r) : |singular a h r z| ≤ 4 := by
  have hR : 0 < Real.sqrt (r^2 + (z-a)^2) := Real.sqrt_pos.mpr (by positivity)
  have hq : |(z-a)/Real.sqrt (r^2 + (z-a)^2)| ≤ 1 := by
    rw [abs_div,abs_of_pos hR,div_le_one hR]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith)
  have ht : |1 + (z-a)/Real.sqrt (r^2 + (z-a)^2)| ≤ 2 :=
    (abs_add_le ..).trans (by rw [abs_one]; linarith)
  have hm : |mass a h| ≤ 2 := by unfold mass; split <;> norm_num
  rw [singular,abs_mul]
  exact (mul_le_mul hm ht (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem remote (p : GreenPotential u a h c) {D : ℝ} (hD : 1 ≤ D)
    (hb : ∀ r z : ℝ, δ ≤ r → (c = 0 ∨ r < c) → 0 ≤ z → z ≤ h → |dr u (r,z)| ≤ D)
    (hδ : 0 < δ) (hr : δ ≤ r) (hw : c = 0 ∨ r < c) (hz : 0 ≤ z) (ht : z < h) :
    |raw u h (r,z) - singular a h r z| ≤ (6/δ^2 + D*h/δ)*r^2 := by
  have hr₀ := hδ.trans_le hr
  have hd : 0 < D := by linarith
  have hq : |∫ t in z..h, r * dr u (r,t)| ≤ r*D*h := by
    rw [← Real.norm_eq_abs]
    have he : ∀ t ∈ uIoc z h, ‖r * dr u (r,t)‖ ≤ r*D := by
      intro t ht'
      have hi := uIoc_subset_uIcc ht'
      rw [uIcc_of_le ht.le] at hi
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos hr₀]
      exact mul_le_mul_of_nonneg_left (hb r t hr hw (hz.trans hi.1) hi.2) hr₀.le
    refine (intervalIntegral.norm_integral_le_of_norm_le_const he).trans ?_
    rw [abs_of_pos (sub_pos.mpr ht)]
    exact mul_le_mul_of_nonneg_left (sub_le_self h hz) (by positivity)
  have ha : 6 ≤ 6/δ^2*r^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith
  have h₁ : r*D*h ≤ D*h/δ*r^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
    have := mul_le_mul_of_nonneg_left hr (show 0 ≤ r*D*h by have := p.positive; positivity)
    linarith
  have he := (abs_sub (raw u h (r,z)) (singular a h r z)).trans
    (add_le_add (abs_add_le (2:ℝ) (∫ t in z..h, r * dr u (r,t))) (singular_bound a h z hr₀))
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  linarith

theorem source (p : GreenPotential u a h c) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r z : ℝ, liquid h c (r,z) →
      |normalized u h c (r,z) - singular a h r (|z|)| ≤ C*r^2 := by
  obtain ⟨δ,W,e⟩ := p.expansion
  obtain ⟨B,hB,hb⟩ := e.bound
  obtain ⟨D,hD,hd⟩ := p.far δ e.radius
  let C := max (1/(h-a)^2 + 2*h*B) (6/δ^2 + D*h/δ)
  refine ⟨max C 1,le_max_right ..,?_⟩
  intro r z hi
  have hr : 0 < r := hi.1
  have hz : |z| < h := hi.2.1
  have hw : c = 0 ∨ r < c := hi.2.2
  have he : normalized u h c (r,z) = raw u h (r,|z|) := by
    rw [← equal_raw hr hw (show |(|z|)| < h by rwa [abs_abs])]
    rcases le_total 0 z with hm|hm
    · rw [abs_of_nonneg hm]
    · rw [abs_of_nonpos hm,p.reflected hr z]
  rw [he]
  rcases lt_or_ge r δ with hδ|hδ
  · exact (e.close p hB hb hr hδ (abs_nonneg _) hz).trans
      (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_left C 1)) (sq_nonneg _))
  · exact (p.remote hD hd e.radius hδ hw (abs_nonneg _) hz).trans
      (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_left C 1)) (sq_nonneg _))

end Nobili.GreenPotential
