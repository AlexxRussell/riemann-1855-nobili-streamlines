module

public import NobiliProofs.Slab.Sum
public import NobiliProofs.Nobili
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Reflected charges

One pair per integer is essential here. Separate unpaired series of
reciprocal distances need not converge absolutely. The scaled form of a
pair extends smoothly to parameter zero and gives absolute convergence
after any number of local differentiations.
-/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili.Images

def loc (a h : ℝ) (n : ℤ) : ℝ := 2*(n:ℝ)*h + a

def gap (a h : ℝ) (n : ℤ) (p : M) : ℝ :=
  p.1 + (p.2 - loc a h n)^2

def charge (a h : ℝ) (n : ℤ) (p : M) : ℝ :=
  1 / Real.sqrt (gap a h n p)

def joined (a h : ℝ) (n : ℤ) (p : M) : ℝ :=
  (-1 : ℝ)^n * (charge a h n p - charge (-a) h n p)

def square (p : M) : M := (p.1^2,p.2)

def pair (a h : ℝ) (n : ℤ) := joined a h n ∘ square

def solution (a h : ℝ) (p : M) : ℝ := ∑' n, pair a h n p

def scaled (a h : ℝ) (q : M × ℝ) : ℝ :=
  q.2^2*q.1.1 + (q.2*(q.1.2-a) - 2*h)^2

def shape (a h : ℝ) (q : M × ℝ) : ℝ :=
  4*a*(q.2*q.1.2-2*h) /
    (Real.sqrt (scaled a h q)*Real.sqrt (scaled (-a) h q)*
      (Real.sqrt (scaled a h q)+Real.sqrt (scaled (-a) h q)))

variable {a h r z : ℝ} {n : ℤ} {p : M}

theorem gap_pos (a h : ℝ) (n : ℤ) (hp : 0 < p.1) :
    0 < gap a h n (square p) := add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (sq_nonneg _)

theorem charge_smooth (hg : 0 < gap a h n p) :
    ContDiffAt ℝ ∞ (charge a h n) p := by
  have hc : ContDiffAt ℝ ∞ (gap a h n) p := by unfold gap; fun_prop
  exact contDiffAt_const.div (hc.sqrt hg.ne') (Real.sqrt_pos_of_pos hg).ne'

theorem scale_eq (a h : ℝ) (p : M) (hn : n ≠ 0) :
    scaled a h (p,step n) = step n ^ 2 * gap a h n p := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [scaled,step,gap,loc]
  field_simp
  ring

theorem scale_pos (a : ℝ) (hh : 0 < h) (p : M) :
    0 < scaled a h (p,0) := by
  simp only [scaled, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add, zero_sub,neg_sq]
  positivity

theorem shape_smooth (a : ℝ) (hh : 0 < h) (p : M) :
    ContDiffAt ℝ ∞ (shape a h) (p,0) := by
  have hd (b : ℝ) : ContDiffAt ℝ ∞ (fun q => Real.sqrt (scaled b h q)) (p,0) := by
    have hq : ContDiffAt ℝ ∞ (scaled b h) (p,0) := by unfold scaled; fun_prop
    exact hq.sqrt (scale_pos b hh p).ne'
  have hf (b : ℝ) := Real.sqrt_pos_of_pos (scale_pos b hh p)
  refine ContDiffAt.div ?_ (((hd a).mul (hd (-a))).mul ((hd a).add (hd (-a)))) ?_
  · fun_prop
  · exact (mul_pos (mul_pos (hf a) (hf (-a))) (add_pos (hf a) (hf (-a)))).ne'

theorem scaled_charge (a h : ℝ) (p : M) (hn : n ≠ 0) :
    charge a h n p = |step n| / Real.sqrt (scaled a h (p,step n)) := by
  rw [scale_eq _ _ _ hn]
  have hw : 0 < |step n| := by unfold step; positivity
  unfold charge
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,div_mul_eq_div_div,
    div_self hw.ne']

theorem pair_eq (hn : n ≠ 0) (h₁ : 0 < scaled a h (p,step n))
    (h₂ : 0 < scaled (-a) h (p,step n)) :
    joined a h n p = wt n • shape a h (p,step n) := by
  let A := Real.sqrt (scaled a h (p,step n))
  let B := Real.sqrt (scaled (-a) h (p,step n))
  have ha : 0 < A := Real.sqrt_pos_of_pos h₁
  have hb : 0 < B := Real.sqrt_pos_of_pos h₂
  have hc : 0 < A+B := add_pos ha hb
  have he : (B-A)*(A+B) = 4*a*step n*(step n*p.2-2*h) := by
    rw [show (B-A)*(A+B) = B^2 - A^2 by ring]
    unfold B A
    rw [Real.sq_sqrt h₂.le,Real.sq_sqrt h₁.le]
    simp only [scaled]
    ring
  rw [joined,scaled_charge a h p hn,scaled_charge (-a) h p hn]
  change (-1:ℝ)^n * (|step n| / A - |step n| / B) =
    (-1:ℝ)^n * |step n| * step n * (4*a*(step n*p.2-2*h)/(A*B*(A+B)))
  have hdiv : |step n| / A - |step n| / B =
      |step n| * (B-A)/(A*B) := by
    rw [div_sub_div _ _ ha.ne' hb.ne']
    ring
  rw [hdiv,← mul_div_assoc,← mul_div_assoc]
  apply (div_eq_div_iff (mul_pos ha hb).ne' (mul_pos (mul_pos ha hb) hc).ne').mpr
  linear_combination (-1:ℝ)^n * |step n| * (A*B) * he

theorem joined_profile (a : ℝ) (hh : 0 < h) (b : M → M) (hb : ContDiffAt ℝ ∞ b p)
    (f : ℤ → M → ℝ) (hf : ∀ᶠ n in cofinite, f n = joined a h n ∘ b)
    (hr : ∀ n, ContDiffAt ℝ ∞ (f n) p) : Profile f p := by
  let B (q : M × ℝ) := (b q.1,q.2)
  have hc : ContDiffAt ℝ ∞ B (p,0) := (hb.comp (p,0) contDiffAt_fst).prodMk contDiffAt_snd
  have hp (c : ℝ) : ∀ᶠ q in 𝓝 (p,(0:ℝ)), 0 < scaled c h (B q) := by
    have hd : ContinuousAt (scaled c h) (B (p,0)) := by unfold scaled; fun_prop
    exact (hd.comp (f := B) hc.continuousAt).eventually (lt_mem_nhds (scale_pos c hh (b p)))
  obtain ⟨U,hU,hQ⟩ := tail ((hp a).and (hp (-a)))
  refine ⟨hr,shape a h ∘ B,(shape_smooth a hh (b p)).comp (f := B) (p,0) hc,U,hU,?_⟩
  filter_upwards [hf,hQ,eventually_cofinite_ne 0] with n hn hq hn'
  intro x hx
  rw [hn]
  exact pair_eq hn' (hq x hx).1 (hq x hx).2

theorem pair_profile (a : ℝ) (hh : 0 < h) (hp : 0 < p.1) :
    Profile (pair a h) p := by
  refine joined_profile a hh square (by unfold square; fun_prop) _ (Eventually.of_forall
    fun _ => rfl) ?_
  have hs : ContDiffAt ℝ ∞ square p := by unfold square; fun_prop
  intro n
  exact (contDiffAt_const.mul ((charge_smooth (gap_pos a h n hp)).sub
    (charge_smooth (gap_pos (-a) h n hp)))).comp (f := square) p hs

theorem solution_smooth (a : ℝ) (hh : 0 < h) (hp : 0 < p.1) :
    ContDiffAt ℝ ∞ (solution a h) p := (pair_profile a hh hp).smooth

end Nobili.Images
