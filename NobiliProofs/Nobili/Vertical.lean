module

public import NobiliProofs.Nobili.Main
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

/-! # The sign of the vertical derivative

Evenness of the reflected solution, convexity of the reciprocal square root
and the strong minimum principle imply strict positivity without invoking
a separate assumption on the derivative of the physical potential.
-/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili

variable {H : E → ℝ} {a h c z : ℝ} {P : E} {x : X}

def Reflected (H : E → ℝ) : Prop := ∀ x z, H (x,-z) = H (x,z)

def dropZ (H : E → ℝ) (P : E) : ℝ := -first H P (unit none)

theorem Jet.shift {f : ℝ → ℝ} {b q t : ℝ}
    (hj : Jet (fun s => f (t+s)) b q) :
    HasDerivAt f b t ∧ HasDerivAt (deriv f) q t := by
  obtain ⟨g,hg,hb,hd⟩ := hj
  have hs (u : ℝ) : HasDerivAt (fun w => w-t) 1 u := (hasDerivAt_id' u).sub_const t
  have ht : Tendsto (fun w => w-t) (𝓝 t) (𝓝 0) := by
    simpa only [sub_self] using (hs t).continuousAt.tendsto
  have he : ∀ᶠ u in 𝓝 t, HasDerivAt f (g (u-t)) u := by
    filter_upwards [ht.eventually hg] with u hu
    simpa [Function.comp_def] using hu.comp u (hs u)
  have hv : deriv f =ᶠ[𝓝 t] fun u => g (u-t) := he.mono fun _ hu => hu.deriv
  refine ⟨by simpa only [sub_self,hb] using he.self_of_nhds, ?_⟩
  apply HasDerivAt.congr_of_eventuallyEq _ hv
  simpa only [Function.comp_def,mul_one] using hd.comp_of_eq t (hs t) (sub_self t).symm

theorem vertical_path (x : X) (z t : ℝ) :
    path (x,z) (unit none) t = (x,z+t) := by simp [path,unit]

theorem vertical_deriv (hs : ContDiffAt ℝ ∞ H (x,z)) :
    HasDerivAt (fun s => H (x,s)) (first H (x,z) (unit none)) z := by
  have hj := path_jet hs (unit none)
  simp only [vertical_path] at hj
  exact (Jet.shift (f := fun s => H (x,s)) hj).1

theorem regular_vertical (hr : reg a h c P) (hp : P.1 ≠ 0) (hz : z ∈ Ioo (-h) h) :
    reg a h c (P.1,z) :=
  ⟨⟨abs_lt.mpr hz,hr.1.2⟩,fun q => hp q.1⟩

theorem cost_convex (p : Profile H a h c) (hs : SmoothOn H a h c)
    (hr : reg a h c P) (hp : P.1 ≠ 0) :
    ConvexOn ℝ (Ioo (-h) h) (fun z => cost H (P.1,z)) := by
  let f (z : ℝ) := cost H (P.1,z)
  have he : ∀ z ∈ Ioo (-h) h, ∃ b q, HasDerivAt f b z ∧
      HasDerivAt (deriv f) q z ∧ 0 ≤ q := by
    intro z hz
    have hu := regular_vertical hr hp hz
    have hj := path_jet (hs _ hu) (unit none)
    have hpos : 0 < H (path (P.1,z) (unit none) 0) := by simpa using p.pos _ hu
    obtain ⟨b,q,hj',_⟩ := hj.power hpos
    have hcost : Jet (fun t => f (z+t)) b q := by
      simpa only [f,cost,vertical_path] using hj'
    have hd := Jet.shift (f := f) hcost
    refine ⟨b,q,hd.1,hd.2,?_⟩
    apply value_second_nonnegative (V := unit none) (b := b) p hu
    apply hj'.congr
    have hev : ∀ᶠ t in 𝓝 0, reg a h c (path (P.1,z) (unit none) t) :=
      (path_cont _ _).continuousAt.eventually ((reg_open a h c).eventually_mem
        (by simpa using hu))
    exact hev.mono (fun _ hw => (value_reg H hw).symm)
  choose b q d1 d2 hn using he
  apply convexOn_of_deriv2_nonneg' (convex_Ioo _ _)
  · exact fun z hz => (d1 z hz).differentiableAt.differentiableWithinAt
  · exact fun z hz => (d2 z hz).differentiableAt.differentiableWithinAt
  · intro z hz
    change 0 ≤ deriv (deriv f) z
    rw [(d2 z hz).deriv]
    exact hn z hz

theorem dropZ_nonnegative (p : Profile H a h c) (hs : SmoothOn H a h c)
    (he : Reflected H) (hr : reg a h c P) (hp : P.1 ≠ 0) (hz : 0 < P.2) :
    0 ≤ dropZ H P := by
  have hc := cost_convex p hs hr hp
  have hpos := p.pos _ hr
  have hder := ((vertical_deriv (x := P.1) (z := P.2) (hs _ hr)).sqrt hpos.ne').inv
    (Real.sqrt_pos.mpr hpos).ne'
  have h₁ : P.2 ∈ Ioo (-h) h := abs_lt.mp hr.1.1
  have h₂ : -P.2 ∈ Ioo (-h) h := abs_lt.mp (by rw [abs_neg]; exact hr.1.1)
  have hle := hc.slope_le_of_hasDerivAt h₂ h₁ (neg_lt_self hz) hder
  have h0 : (0:ℝ) ≤ -(first H P (unit none) / (2 * Real.sqrt (H P))) / Real.sqrt (H P)^2 := by
    simpa only [slope_def_field,cost,he _ _,sub_self,zero_div] using hle
  have hn := Real.sqrt_pos.mpr hpos
  by_contra! ht
  unfold dropZ at ht
  have hgt : 0 < first H P (unit none) := by linarith
  exact h0.not_gt (div_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hgt (by positivity)))
    (by positivity))

theorem dropZ_regular (p : Profile H a h c) (hs : SmoothOn H a h c) :
    RegularField (dropZ H) {P | reg a h c P} := by
  have hd : dropZ H = fun Q => field 0 H Q + (-1) * field 1 H Q := by
    funext Q
    simp only [dropZ, field, expand, first]
    rw [show ray 1 Q = ray 0 Q + unit none by simp [ray,unit], map_add]
    ring
  rw [hd]
  intro Q hq
  have hu := (fields p hs 0).1 Q hq
  have hv := (fields p hs 1).1 Q hq
  refine ⟨hu.1.add (contDiffAt_const.mul hv.1), ?_⟩
  simpa only [mul_zero,zero_add] using hu.2.add (hv.2.scale (-1))

theorem dropZ_zero_near (p : Profile H a h c) (hs : SmoothOn H a h c)
    (he : Reflected H) (hr : reg a h c P) (hp : P.1 ≠ 0) (hz : 0 < P.2)
    (h0 : dropZ H P = 0) : ∀ᶠ Q in 𝓝 P, dropZ H Q = 0 := by
  apply trace_strong_min (K := 0) _ h0
  filter_upwards [(reg_open a h c).eventually_mem hr, continuous_fst.continuousAt.eventually_ne hp,
    continuous_snd.continuousAt.eventually (eventually_gt_nhds hz)] with Q hq hq' hz'
  have hv := dropZ_regular p hs Q hq
  exact ⟨hv.1.continuousAt,dropZ_nonnegative p hs he hq hq' hz',0,hv.2,by simp⟩

/-- A vertical line through a zero would consist entirely of zeros up to the
upper face. That would make H constant there, contrary to its boundary data. -/
theorem dropZ_positive (p : Profile H a h c) (hs : SmoothOn H a h c)
    (he : Reflected H) (hr : reg a h c P) (hp : P.1 ≠ 0) (hz : 0 < P.2) :
    0 < dropZ H P := by
  apply lt_of_le_of_ne (dropZ_nonnegative p hs he hr hp hz)
  intro heq
  let R (t : ℝ) := (P.1,t)
  let U := {t | t ∈ Ioo 0 h ∧ dropZ H (R t) = 0}
  let V := Ioo 0 h ∩ Uᶜ
  have htop := p.height.trans_le p.top
  have hq : ∀ t ∈ Ioo 0 h, reg a h c (R t) := by
    intro t ht
    exact regular_vertical hr hp ⟨(neg_neg_of_pos htop).trans ht.1,ht.2⟩
  have hc : Continuous R := continuous_const.prodMk continuous_id
  have hP : P.2 ∈ Ioo 0 h := ⟨hz,(abs_lt.mp hr.1.1).2⟩
  have hu : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    exact (isOpen_Ioo.eventually_mem ht.1).and (hc.continuousAt.eventually
      (dropZ_zero_near p hs he (hq t ht.1) hp ht.1.1 ht.2))
  have hv : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hh : dropZ H (R t) ≠ 0 := fun q => ht.2 ⟨ht.1,q⟩
    have hne := ((dropZ_regular p hs _ (hq t ht.1)).1.continuousAt.comp
      hc.continuousAt).eventually_ne hh
    filter_upwards [isOpen_Ioo.eventually_mem ht.1, hne] with u htu hne'
    exact ⟨htu, fun h => hne' h.2⟩
  have hd : Disjoint U V := disjoint_left.mpr fun _ hx hy => hy.2 hx
  have hsub : Ioo 0 h ⊆ U ∪ V :=
    fun _ ht => or_iff_not_imp_left.mpr fun hn => ⟨ht,hn⟩
  have hAll : Ioo 0 h ⊆ U :=
    isPreconnected_Ioo.subset_left_of_subset_union hu hv hd hsub ⟨P.2,hP,hP,heq.symm⟩
  have hd0 : ∀ t ∈ Ioo 0 h, HasDerivAt (fun s => H (R s)) 0 t := by
    intro t ht
    have hy : -first H (R t) (unit none) = 0 := (hAll ht).2
    rw [← neg_eq_zero.mp hy]
    exact vertical_deriv (hs _ (hq t ht))
  have hcst : ∀ t ∈ Ioo 0 h, H (R t) = H P := by
    intro t ht
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu => (hd0 u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hd0 u hu).deriv) ht hP
  have hlim : Tendsto (fun t => H (R t)) (𝓝[<] h) (𝓝 (H (R h))) :=
    ((p.cont (R h) (fun q => hp q.1)).comp hc.continuousAt).continuousWithinAt
  have hx : H (R h) = H P := by
    apply tendsto_nhds_unique hlim
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsLT htop] with t ht
    exact (hcst t ht).symm
  have hn : ¬innerCyl h c (R h) := fun k => k.1.not_ge (le_abs_self h)
  exact (p.pos P hr).ne' (hx.symm.trans (p.outer _ hn (fun q => hp q.1)))

end Nobili
