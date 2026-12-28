module

public import NobiliProofs.Nobili.Smooth
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Excluding a ray of double zeros

If the two dilation fields vanish on an open and relatively closed set,
the scaled value of H is constant on each regular ray starting there.
Continuity and the zero exterior make the ray continue for all positive
parameters, contradicting the bounded height.
-/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili

variable {H : E → ℝ} {a h c d : ℝ} {P : E}

def zeros (H : E → ℝ) (a h c d : ℝ) : Set E :=
  {Q | reg a h c Q ∧ field d H Q = 0 ∧ secondField d H Q = 0}

def scaled (H : E → ℝ) (P V : E) (t : ℝ) : ℝ := (1+t)^2 * H (path P V t)

@[simp] theorem path_zero (P V : E) : path P V 0 = P := by simp [path]

theorem path_cont (P V : E) : Continuous (path P V) := by unfold path; fun_prop

theorem path_deriv (P V : E) (t : ℝ) : HasDerivAt (path P V) V t := by
  exact (((hasDerivAt_id' t).smul_const V).const_add P).congr_deriv (one_smul ℝ V)

theorem path_diff {V : E} {t : ℝ} (hp : DifferentiableAt ℝ H (path P V t)) :
    HasDerivAt (fun s => H (path P V s)) (first H (path P V t) V) t :=
  hp.hasFDerivAt.comp_hasDerivAt t (path_deriv P V t)

theorem scaled_deriv {t : ℝ} (hp : DifferentiableAt ℝ H (path P (ray d P) t)) :
    HasDerivAt (scaled H P (ray d P)) ((1+t) * field d H (path P (ray d P) t)) t := by
  have he : ray d (path P (ray d P) t) = (1+t) • ray d P := by
    unfold ray path
    module
  refine ((((hasDerivAt_id' t).const_add 1).pow 2).mul (path_diff hp)).congr_deriv ?_
  simp only [field, expand, first, he, map_smul, smul_eq_mul, Nat.reduceSub, Pi.pow_apply]
  ring

private theorem ray_fst (P : E) (d t : ℝ) : (path P (ray d P) t).1 = (1+t) • P.1 := by
  simp [path, ray, add_smul]

private theorem ray_ne (hp : P.1 ≠ 0) {t : ℝ} (ht : -1 < t) :
    ¬seg a (path P (ray d P) t) := by
  intro he
  have hh := he.1
  rw [ray_fst] at hh
  exact smul_ne_zero (show 1+t ≠ 0 by linarith) hp hh

private theorem stays (p : Profile H a h c)
    (dh : ∀ X, reg a h c X → DifferentiableAt ℝ H X)
    (da : ∀ X, reg a h c X → ContinuousAt (field d H) X)
    (db : ∀ X, reg a h c X → ContinuousAt (secondField d H) X)
    (ho : IsOpen (zeros H a h c d)) (hp : P.1 ≠ 0) (hz : P ∈ zeros H a h c d) :
    ∀ t : ℝ, -1 < t → reg a h c (path P (ray d P) t) := by
  let R := path P (ray d P)
  let G := scaled H P (ray d P)
  let U := R ⁻¹' (zeros H a h c d)
  let W := U ∩ G ⁻¹' {H P}
  have hc : Continuous R := path_cont _ _
  have hu : IsOpen U := ho.preimage hc
  have hd : ∀ t ∈ U, HasDerivAt G 0 t := by
    intro t ht
    have hq : R t ∈ zeros H a h c d := ht
    have hh := scaled_deriv (P := P) (d := d) (t := t) (dh _ hq.1)
    rw [show field d H (path P (ray d P) t) = 0 from hq.2.1, mul_zero] at hh
    exact hh
  have hw : IsOpen W := hu.isOpen_inter_preimage_of_deriv_eq_zero
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) _
  have hv : IsOpen (Ioi (-1) ∩ Wᶜ) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro t ht
    apply inter_mem (isOpen_Ioi.mem_nhds ht.1)
    have hn : ¬seg a (R t) := ray_ne hp ht.1
    have con : ContinuousAt G t := by
      have hp₁ : ContinuousAt (fun s : ℝ => (1+s)^2) t := by fun_prop
      exact hp₁.mul ((p.cont (R t) hn).comp hc.continuousAt)
    by_cases he : G t = H P
    · have hr : reg a h c (R t) := by
        refine ⟨Classical.byContradiction fun hf => ?_, hn⟩
        have hh : H (R t) = 0 := p.outer _ hf hn
        have h0 : G t = 0 := by change (1+t)^2 * H (R t) = 0; rw [hh, mul_zero]
        exact (p.pos P hz.1).ne' (he.symm.trans h0)
      by_cases ha : field d H (R t) = 0
      · have hb : secondField d H (R t) ≠ 0 := fun eq => ht.2 ⟨⟨hr,ha,eq⟩,he⟩
        filter_upwards [((db _ hr).comp hc.continuousAt).eventually_ne hb] with s hs
        exact fun q => hs q.1.2.2
      · filter_upwards [((da _ hr).comp hc.continuousAt).eventually_ne ha] with s hs
        exact fun q => hs q.1.2.1
    · filter_upwards [con.eventually_ne he] with s hs
      exact fun q => hs q.2
  have hdj : Disjoint W (Ioi (-1) ∩ Wᶜ) :=
    disjoint_left.mpr fun _ hx hy => hy.2 hx
  have hsub : Ioi (-1) ⊆ W ∪ (Ioi (-1) ∩ Wᶜ) := by
    intro t ht
    exact or_iff_not_imp_left.mpr fun hn => ⟨ht,hn⟩
  have he : (Ioi (-1) ∩ W).Nonempty := by
    refine ⟨0, show (-1:ℝ) < 0 by norm_num, ?_, ?_⟩
    · change path P (ray d P) 0 ∈ zeros H a h c d
      rwa [path_zero]
    · change scaled H P (ray d P) 0 = H P
      simp [scaled]
  have hs := isPreconnected_Ioi.subset_left_of_subset_union hw hv hdj hsub he
  intro t ht
  exact (hs ht).1.1

private theorem no_tilt (p : Profile H a h c)
    (dh : ∀ X, reg a h c X → DifferentiableAt ℝ H X)
    (da : ∀ X, reg a h c X → ContinuousAt (field d H) X)
    (db : ∀ X, reg a h c X → ContinuousAt (secondField d H) X)
    (ho : IsOpen (zeros H a h c d)) (hp : P.1 ≠ 0) (hz : P ∈ zeros H a h c d) :
    P.2 + d = 0 := by
  by_contra hn
  have hh := p.height.trans_le p.top
  have he := abs_pos.mpr hn
  let t := (h + |P.2|) / |P.2+d|
  have ht : 0 < t := by unfold t; positivity
  have hb := (stays p dh da db ho hp hz t (by linarith)).1.1
  have eq : (path P (ray d P) t).2 = P.2 + t * (P.2+d) := by simp [path, ray, mul_add]
  rw [eq] at hb
  have hs := abs_sub (P.2 + t * (P.2+d)) P.2
  rw [add_sub_cancel_left, abs_mul, abs_of_pos ht, show t * |P.2+d| = h + |P.2| from
    div_mul_cancel₀ _ he.ne'] at hs
  linarith

theorem escape (p : Profile H a h c)
    (dh : ∀ X, reg a h c X → DifferentiableAt ℝ H X)
    (da : ∀ X, reg a h c X → ContinuousAt (field d H) X)
    (db : ∀ X, reg a h c X → ContinuousAt (secondField d H) X)
    (ho : IsOpen (zeros H a h c d)) (hp : P.1 ≠ 0) : P ∉ zeros H a h c d := by
  intro hz
  have hh := no_tilt p dh da db ho hp hz
  have hc : Continuous (fun t : ℝ => (P.1,P.2+t)) := by fun_prop
  have hv : ∀ᶠ t : ℝ in 𝓝 0, (P.1,P.2+t) ∈ zeros H a h c d :=
    hc.continuousAt.eventually (ho.eventually_mem (by simpa using hz))
  obtain ⟨t,ht,he⟩ := ((hv.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hu : P.2 + t + d = 0 := no_tilt p dh da db ho (P := (P.1,P.2+t)) hp ht
  linarith [show 0 < t from he]

end Nobili
