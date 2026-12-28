module

public import NobiliProofs.Slab.Delta

@[expose] public section

/-! Linearity and termwise differentiation of the cylindrical equation. -/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili.Images

variable {a h r z : ℝ} {n : ℤ} {f g : M → ℝ} {p : M}

theorem weighted_d (b : ℝ) (e : M) (hf : ContDiffAt ℝ ∞ f p)
    (hg : ContDiffAt ℝ ∞ g p) :
    fderiv ℝ (fun q => b * (f q - g q)) p e =
    b * (fderiv ℝ f p e - fderiv ℝ g p e) := by
  have hd := ((hf.differentiableAt (by simp)).hasFDerivAt.sub
    (hg.differentiableAt (by simp)).hasFDerivAt).const_smul b
  exact DFunLike.congr_fun hd.fderiv e

theorem weighted_dd (b : ℝ) (e : M) (hp : 0 < p.1)
    (hf : ∀ q : M, 0 < q.1 → ContDiffAt ℝ ∞ f q)
    (hg : ∀ q : M, 0 < q.1 → ContDiffAt ℝ ∞ g q) :
    fderiv ℝ (fun y => fderiv ℝ (fun q => b * (f q - g q)) y e) p e =
    b * (fderiv ℝ (fun y => fderiv ℝ f y e) p e -
      fderiv ℝ (fun y => fderiv ℝ g y e) p e) := by
  have he : (fun y => fderiv ℝ (fun q => b * (f q - g q)) y e) =ᶠ[𝓝 p]
      fun y => b * (fderiv ℝ f y e - fderiv ℝ g y e) := by
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hp)] with y hy
    exact weighted_d b e (hf y hy) (hg y hy)
  rw [he.fderiv_eq]
  exact weighted_d b e (((hf p hp).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
    (((hg p hp).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)

theorem pair_r (a h z : ℝ) (n : ℤ) (hr : 0 < r) :
    dr (pair a h n) (r,z) = (-1:ℝ)^n *
      (first r (z-loc a h n) - first r (z-loc (-a) h n)) := by
  rw [← atom_r _ _ hr,← atom_r _ _ hr]
  exact weighted_d ((-1:ℝ)^n) (1,0)
    (atom_smooth (loc a h n) (p := (r,z)) hr) (atom_smooth (loc (-a) h n) hr)

theorem pair_lap (a h z : ℝ) (n : ℤ) (hr : 0 < r) :
    lap (pair a h n) (r,z) = 0 := by
  let f := atom (loc a h n)
  let g := atom (loc (-a) h n)
  let b := (-1:ℝ)^n
  have hf (q : M) (hq : 0 < q.1) : ContDiffAt ℝ ∞ f q := atom_smooth _ hq
  have hg (q : M) (hq : 0 < q.1) : ContDiffAt ℝ ∞ g q := atom_smooth _ hq
  have ht : lap (pair a h n) (r,z) = b * (lap f (r,z) - lap g (r,z)) := by
    change lap (fun q => b * (f q - g q)) (r,z) = _
    unfold lap dr dz
    rw [weighted_dd b (1,0) (p := (r,z)) hr hf hg,
      weighted_d b (1,0) (hf (r,z) hr) (hg (r,z) hr),
      weighted_dd b (0,1) (p := (r,z)) hr hf hg]
    ring
  rw [ht, show lap f (r,z) = 0 from atom_harmonic _ _ hr,
    show lap g (r,z) = 0 from atom_harmonic _ _ hr, sub_self,mul_zero]

theorem solution_r (a : ℝ) (hh : 0 < h) (hr : 0 < r) (z : ℝ) :
    HasSum (fun n => dr (pair a h n) (r,z)) (dr (solution a h) (r,z)) := by
  have hp := pair_profile a hh (p := (r,z)) hr
  have ht : dr (solution a h) (r,z) = ∑' n, dr (pair a h n) (r,z) :=
    (hp.along (1,0)).self_of_nhds
  rw [ht]
  exact (hp.partials (1,0)).converges.hasSum

theorem solution_lap (a : ℝ) (hh : 0 < h) (hr : 0 < r) (z : ℝ) :
    lap (solution a h) (r,z) = 0 := by
  have hp := pair_profile a hh (p := (r,z)) hr
  have h₁ : HasSum (fun n => dr (dr (pair a h n)) (r,z))
      (dr (dr (solution a h)) (r,z)) := by
    have ht : dr (dr (solution a h)) (r,z) = ∑' n, dr (dr (pair a h n)) (r,z) :=
      hp.second (1,0)
    rw [ht]
    exact ((hp.partials (1,0)).partials (1,0)).converges.hasSum
  have h₂ : HasSum (fun n => dz (dz (pair a h n)) (r,z))
      (dz (dz (solution a h)) (r,z)) := by
    have ht : dz (dz (solution a h)) (r,z) = ∑' n, dz (dz (pair a h n)) (r,z) :=
      hp.second (0,1)
    rw [ht]
    exact ((hp.partials (0,1)).partials (0,1)).converges.hasSum
  have he : HasSum (fun n => lap (pair a h n) (r,z)) (lap (solution a h) (r,z)) :=
    (h₁.add ((solution_r a hh hr z).div_const r)).add h₂
  exact he.unique (hasSum_zero.congr_fun (fun n => pair_lap a h z n hr))

end Nobili.Images
