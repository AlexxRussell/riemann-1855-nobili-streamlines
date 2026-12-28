module

public import NobiliProofs.Nobili.Current
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# The physical meridian

Radius and height are ordinary real variables. The source height a and the
depth h have not been rescaled. For c = 0 the wall condition is absent.
The lower plate has been reflected. Outside the cylinder extend the
stream by its constant outer face value 2. The lift below needs no
hypothesis on the sign of the stream or any of its derivatives.
-/

open Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Nobili

abbrev M := ℝ × ℝ

def dr (v : M → ℝ) (p : M) : ℝ := fderiv ℝ v p (1,0)
def dz (v : M → ℝ) (p : M) : ℝ := fderiv ℝ v p (0,1)

def numerator (v : M → ℝ) (p : M) : ℝ :=
  dr (dr v) p * dz v p ^ 2 - 2 * dr (dz v) p * dr v p * dz v p + dz (dz v) p * dr v p ^ 2

def kappa (v : M → ℝ) (p : M) : ℝ :=
  numerator v p / (Real.sqrt (dr v p ^ 2 + dz v p ^ 2)) ^ 3

def liquid (h c : ℝ) (p : M) : Prop :=
  0 < p.1 ∧ |p.2| < h ∧ (c = 0 ∨ p.1 < c)

/-- At a regular point of the upper axis, (2-v)/(2r²) is smooth in r² and z.
At the outer face it is continuous with zero boundary value. On the source
segment no regularity is prescribed, and the arbitrary axis values can be
chosen even. Values of q at negative squared radii simply provide germs. -/
structure AxisExtension (v q : M → ℝ) (a h : ℝ) : Prop where
  quotient : ∀ r z, 0 < r → v (r,z) = 2 - 2 * r^2 * q (r^2,z)
  even : ∀ z, q (0,-z) = q (0,z)
  cont : ∀ z, a < |z| → ContinuousAt q (0,z)
  smooth : ∀ z, a < |z| → |z| < h → ContDiffAt ℝ ∞ q (0,z)
  outer : ∀ z, a < |z| → h ≤ |z| → q (0,z) = 0

/-- The Stokes equations, regularity and boundary data of a normalized
point current. The estimate is the point-source expansion with bounded
regular part after division by r². Its singular coefficient doubles at
the surface. -/
structure StokesStream (u v : M → ℝ) (a h c : ℝ) : Prop where
  height : 0 < a
  top : a ≤ h
  wall : 0 ≤ c
  potential : ∀ p, liquid h c p → ContDiffAt ℝ ∞ u p
  smooth : ∀ p, liquid h c p → ContDiffAt ℝ ∞ v p
  cont : ∀ p : M, 0 < p.1 → ContinuousAt v p
  outer : ∀ p : M, 0 < p.1 → ¬liquid h c p → v p = 2
  reflect : ∀ r z, 0 < r → v (r,-z) = v (r,z)
  radial_eq : ∀ p, liquid h c p → dr v p = p.1 * dz u p
  vertical_eq : ∀ p, liquid h c p → dz v p = -p.1 * dr u p
  axis : ∃ q, AxisExtension v q a h
  source : ∃ C : ℝ, 1 ≤ C ∧ ∀ r z, liquid h c (r,z) →
    |v (r,z) - (if a = h then 2 else 1) *
      (1 + (|z|-a) / Real.sqrt (r^2 + (|z|-a)^2))| ≤ C * r^2

def project (P : E) : M := (‖P.1‖,P.2)
def squareMap (P : E) : M := (‖P.1‖ ^ 2,P.2)
def liftQ (q : M → ℝ) (P : E) : ℝ := q (squareMap P)

variable {u v q : M → ℝ} {a h c : ℝ} {P : E}

theorem liquid_project (hp : P.1 ≠ 0) (hr : innerCyl h c P) : liquid h c (project P) :=
  ⟨norm_pos_iff.mpr hp,hr⟩

theorem project_smooth (hp : P.1 ≠ 0) : ContDiffAt ℝ ∞ project P :=
  (contDiffAt_fst.norm ℝ hp).prodMk contDiffAt_snd

theorem square_smooth (P : E) : ContDiffAt ℝ ∞ squareMap P :=
  (contDiffAt_fst.norm_sq ℝ).prodMk contDiffAt_snd

theorem AxisExtension.agree (e : AxisExtension v q a h) (hp : P.1 ≠ 0) :
    stream (liftQ q) =ᶠ[𝓝 P] v ∘ project := by
  filter_upwards [continuous_fst.continuousAt.eventually_ne hp] with Q hq
  exact (e.quotient ‖Q.1‖ Q.2 (norm_pos_iff.mpr hq)).symm

theorem AxisExtension.divide (e : AxisExtension v q a h) (hp : P.1 ≠ 0) :
    liftQ q =ᶠ[𝓝 P] (fun Q => (2 - v (project Q)) / (2 * ‖Q.1‖ ^ 2)) := by
  filter_upwards [continuous_fst.continuousAt.eventually_ne hp] with Q hq
  have h := norm_pos_iff.mpr hq
  apply (eq_div_iff (by positivity : 2 * ‖Q.1‖ ^ 2 ≠ 0)).mpr
  unfold project liftQ squareMap
  rw [e.quotient _ _ h]
  ring

theorem StokesStream.regular (p : StokesStream u v a h c) (e : AxisExtension v q a h)
    (hr : reg a h c P) : ContDiffAt ℝ ∞ (liftQ q) P := by
  by_cases hp : P.1 = 0
  · have hs : a < |P.2| := lt_of_not_ge (fun hz => hr.2 ⟨hp,hz⟩)
    have hq : ContDiffAt ℝ ∞ q (squareMap P) := by
      simpa [squareMap,hp] using e.smooth _ hs hr.1.1
    exact hq.comp P (square_smooth P)
  · have hv := (p.smooth _ (liquid_project hp hr.1)).comp P (project_smooth hp)
    have hn := norm_pos_iff.mpr hp
    have ht : ContDiffAt ℝ ∞ (fun Q : E => (2 - v (project Q)) / (2 * ‖Q.1‖ ^ 2)) P :=
      (contDiffAt_const.sub hv).div (contDiffAt_const.mul (contDiffAt_fst.norm_sq ℝ))
        (by change (2:ℝ) * ‖P.1‖ ^ 2 ≠ 0; positivity)
    exact ht.congr_of_eventuallyEq (e.divide hp)

theorem StokesStream.cont_lift (p : StokesStream u v a h c) (e : AxisExtension v q a h)
    (hr : ¬seg a P) : ContinuousAt (liftQ q) P := by
  by_cases hp : P.1 = 0
  · have hs : a < |P.2| := lt_of_not_ge (fun hz => hr ⟨hp,hz⟩)
    have hq : ContinuousAt q (squareMap P) := by
      simpa [squareMap,hp] using e.cont _ hs
    exact hq.comp (square_smooth P).continuousAt
  · have hn := norm_pos_iff.mpr hp
    have hv := (p.cont (project P) hn).comp (project_smooth hp).continuousAt
    have ht : ContinuousAt (fun Q : E => (2 - v (project Q)) / (2 * ‖Q.1‖ ^ 2)) P :=
      (continuousAt_const.sub hv).div (continuousAt_const.mul (continuous_fst.continuousAt.norm.pow 2))
        (by change (2:ℝ) * ‖P.1‖ ^ 2 ≠ 0; positivity)
    exact ht.congr (e.divide hp).symm

theorem StokesStream.outer_lift (p : StokesStream u v a h c) (e : AxisExtension v q a h)
    (hr : ¬innerCyl h c P) (hs : ¬seg a P) : liftQ q P = 0 := by
  by_cases hp : P.1 = 0
  · have hd : a < |P.2| := lt_of_not_ge (fun hz => hs ⟨hp,hz⟩)
    have hh : h ≤ |P.2| := by
      apply le_of_not_gt
      intro hz
      apply hr
      refine ⟨hz,or_iff_not_imp_left.mpr (fun hc => ?_)⟩
      simpa [hp] using lt_of_le_of_ne p.wall (Ne.symm hc)
    simpa [liftQ,squareMap,hp] using e.outer _ hd hh
  · rw [(e.divide hp).self_of_nhds]
    change (2 - v (project P)) / (2 * ‖P.1‖ ^ 2) = 0
    rw [p.outer (project P) (norm_pos_iff.mpr hp) (fun hi => hr hi.2),sub_self,zero_div]

theorem StokesStream.even_lift (p : StokesStream u v a h c) (e : AxisExtension v q a h)
    (x : X) (z : ℝ) : liftQ q (x,-z) = liftQ q (x,z) := by
  by_cases hx : x = 0
  · simpa [liftQ,squareMap,hx] using e.even z
  · rw [(e.divide (P := (x,-z)) hx).self_of_nhds,(e.divide (P := (x,z)) hx).self_of_nhds]
    simp only [project,p.reflect _ z (norm_pos_iff.mpr hx)]

end Nobili
