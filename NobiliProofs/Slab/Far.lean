module

public import NobiliProofs.Slab.Component

@[expose] public section

/-! A common summable bound for the potential and its radial derivative, off each axis tube. -/

open Filter Topology Set
noncomputable section
namespace Nobili.Images

def lower (b h : ℝ) (n : ℤ) : ℝ :=
  if n ∈ Icc (-1 : ℤ) 1 then b else |(n:ℝ)| * h

def major (a b h : ℝ) (n : ℤ) : ℝ := 2*(a+1)/(lower b h n)^2

variable {a b h r z t d m : ℝ}

theorem major_summable (a b h : ℝ) : Summable (major a b h) := by
  have he : Summable (fun n : ℤ => 1 / (n : ℝ)^2) := Real.summable_one_div_int_pow.mpr (by decide)
  refine (he.mul_left (2*(a+1)/h^2)).congr_cofinite ?_
  filter_upwards [(Set.finite_Icc (-1:ℤ) 1).compl_mem_cofinite] with n hn
  rw [major,lower,ite_eq_right (show n ∉ Icc (-1:ℤ) 1 from hn), mul_pow,sq_abs]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem lower_pos (hb : 0 < b) (hh : 0 < h) (n : ℤ) : 0 < lower b h n := by
  rw [lower]
  split_ifs with hn
  · exact hb
  have hne : n ≠ 0 := by intro he; subst n; norm_num at hn
  positivity

theorem denominator (hr : b ≤ r) (hh : 0 < h) (hz : z ∈ Icc 0 h)
    (ha : |a| ≤ h) (n : ℤ) :
    lower b h n ≤ Real.sqrt (r^2+(z-loc a h n)^2) := by
  rw [lower]
  split_ifs with hn
  · exact hr.trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))
  have ht : 2 ≤ |(n:ℝ)| := by
    have h₂ : 2 ≤ |n| := by
      simp only [mem_Icc] at hn
      rcases le_total 0 n with hn' | hn'
      · rw [abs_of_nonneg hn']
        omega
      · rw [abs_of_nonpos hn']
        omega
    exact_mod_cast h₂
  apply le_trans _ (Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg (r:ℝ))))
  have hs := abs_add_le (z-loc a h n) (a-z)
  rw [show z-loc a h n+(a-z) = -(2*(n:ℝ)*h) by unfold loc; ring,abs_neg,
    abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos hh] at hs
  have hd : |a-z| ≤ 2*h := abs_le.mpr ⟨by linarith [(abs_le.mp ha).1,hz.2],
    by linarith [(abs_le.mp ha).2,hz.1]⟩
  linarith only [hs,hd,mul_le_mul_of_nonneg_right ht hh.le]

theorem first_bound (hr : 0 < r) (hm : 0 < m) (ht : m ≤ Real.sqrt (r^2+t^2)) :
    |first r t| ≤ 1/m^2 := by
  let A := Real.sqrt (r^2+t^2)
  have he : r^2+t^2 = A^2 := (Real.sq_sqrt (by positivity)).symm
  have hA : 0 < A := hm.trans_le ht
  have h₁ : r ≤ A := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  rw [first,kernel,abs_mul,abs_div,abs_neg,abs_of_pos hr,
    abs_of_pos (by positivity : 0 < r^2+t^2),abs_of_pos (one_div_pos.mpr hA)]
  change r/(r^2+t^2)*(1/A) ≤ _
  rw [he]
  have he' : r/A^2*(1/A) ≤ A/A^2*(1/A) := by gcongr
  refine he'.trans ?_
  rw [show A/A^2*(1/A)=1/A^2 by field_simp]
  gcongr

theorem potential_bound (ha : 0 < a) (hm : 0 < m)
    (hp : m ≤ Real.sqrt (r^2+(t-a)^2)) (hq : m ≤ Real.sqrt (r^2+(t+a)^2)) :
    |kernel r (t-a)-kernel r (t+a)| ≤ 2*a/m^2 := by
  let A := Real.sqrt (r^2+(t-a)^2)
  let B := Real.sqrt (r^2+(t+a)^2)
  have hA : 0 < A := hm.trans_le hp
  have hB : 0 < B := hm.trans_le hq
  have h₁ : |t-a| ≤ A := Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have h₂ : |t+a| ≤ B := Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have he : |B-A| ≤ 2*a := by
    have hd : (B-A)*(A+B)=2*a*((t-a)+(t+a)) := by
      rw [show (B-A)*(A+B) = B^2-A^2 by ring]
      unfold A B
      rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      ring
    have hh := congrArg abs hd
    rw [abs_mul,abs_of_pos (add_pos hA hB),abs_mul,abs_of_pos (by positivity : 0 < 2*a)] at hh
    apply le_of_mul_le_mul_right _ (add_pos hA hB)
    rw [hh]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₁ h₂)) (by positivity)
  change |1/A-1/B| ≤ _
  rw [div_sub_div _ _ hA.ne' hB.ne',one_mul,mul_one,abs_div,abs_of_pos (mul_pos hA hB),sq]
  exact div_le_div₀ (by positivity) he (by positivity) (mul_le_mul hp hq hm.le hA.le)

theorem bounds (ha : 0 < a) (hah : a ≤ h) (hb : 0 < b) (hr : b ≤ r)
    (hz : z ∈ Icc 0 h) (n : ℤ) :
    |pair a h n (r,z)| ≤ major a b h n ∧
    |dr (pair a h n) (r,z)| ≤ major a b h n := by
  have hh := ha.trans_le hah
  have hm := lower_pos hb hh n
  have hp := denominator hr hh hz (a := a) (by rwa [abs_of_pos ha]) n
  have hq := denominator hr hh hz (a := -a) (by rwa [abs_neg,abs_of_pos ha]) n
  have hr' := hb.trans_le hr
  constructor
  · change |(-1:ℝ)^n * (kernel r (z-loc a h n)-kernel r (z-loc (-a) h n))| ≤ _
    rw [abs_mul,abs_neg_one_zpow,one_mul]
    rw [show z-loc a h n=z-2*(n:ℝ)*h-a by unfold loc; ring] at hp ⊢
    rw [show z-loc (-a) h n=z-2*(n:ℝ)*h+a by unfold loc; ring] at hq ⊢
    unfold major
    exact (potential_bound ha hm hp hq).trans
      (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
  · rw [pair_r _ _ _ _ hr',abs_mul,abs_neg_one_zpow,one_mul]
    refine (abs_sub _ _).trans ((add_le_add (first_bound hr' hm hp) (first_bound hr' hm hq)).trans ?_)
    rw [← add_div,major]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

theorem bounded (ha : 0 < a) (hah : a ≤ h) (hb : 0 < b) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ r z : ℝ, b ≤ r → z ∈ Icc 0 h →
    |solution a h (r,z)| ≤ D ∧ |dr (solution a h) (r,z)| ≤ D := by
  have hs := (major_summable a b h).hasSum
  refine ⟨max 1 (∑' n, major a b h n),le_max_left _ _,?_⟩
  intro r z hr hz
  have h₁ := (pair_profile a (ha.trans_le hah) (p := (r,z)) (hb.trans_le hr)).converges.hasSum
  have h₂ := solution_r a (ha.trans_le hah) (hb.trans_le hr) z
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  constructor
  · exact (h₁.norm_le_of_bounded hs (fun n => by rw [Real.norm_eq_abs]; exact (bounds ha hah hb hr hz n).1)).trans
      (le_max_right _ _)
  · exact (h₂.norm_le_of_bounded hs (fun n => by rw [Real.norm_eq_abs]; exact (bounds ha hah hb hr hz n).2)).trans
      (le_max_right _ _)

end Nobili.Images
