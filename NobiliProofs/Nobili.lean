module

public import NobiliProofs.Nobili.Curvature
public import NobiliProofs.Nobili.Signs
public import NobiliProofs.Nobili.Lift
public import NobiliProofs.Nobili.Section
public import NobiliProofs.Nobili.Graphs

@[expose] public section

/-!
# Riemann's current lines for the Nobili experiment

The signed curvature is strictly positive at every point of the physical
open meridian, including the case of a surface source with no lateral wall.
The stream potential is given. No existence theorem for the Green problem
is used. See StokesStream for the precise regularity and normalization.
-/

open Filter Topology
open scoped ContDiff
noncomputable section
namespace Nobili

theorem Current.strict {U H : E → ℝ} {a h c : ℝ} (p : Current U H a h c)
    (P : E) (hi : innerCyl h c P) (hp : P.1 ≠ 0) (hz : 0 < P.2) :
    0 < vz H P ∧ 0 < K H P ∧ 0 < curvature H P := by
  have hr : reg a h c P := ⟨hi,fun q => hp q.1⟩
  exact ⟨vz_positive p.profile p.smooth p.reflect hr hp hz,
    K_positive p.profile p.smooth p.reflect hr hp hz,
    curvature_positive p.profile p.smooth p.reflect hr hp hz⟩

theorem embed_radial {p : M} (hp : 0 < p.1) : embed (1,0) = radial (embed p) := by
  unfold radial
  rw [embed_radius hp]
  change ((1:ℝ) • poleAxis,(0:ℝ)) = (p.1⁻¹ • (p.1 • poleAxis),(0:ℝ))
  rw [inv_smul_smul₀ hp.ne',one_smul]

theorem embed_vertical : embed (0,1) = unit none := by
  simp [unit]

theorem StokesStream.signs {u v : M → ℝ} {a h c : ℝ} (s : StokesStream u v a h c)
    (p : M) (hi : liquid h c p) (hz : 0 < p.2) :
    0 < dz v p ∧ 0 < numerator v p ∧ 0 < kappa v p := by
  obtain ⟨q,e⟩ := s.axis
  have hc := s.current e
  have hr := embed_inside hi
  have hp := embed_nonzero hi.1
  have hn := hc.strict (embed p) hr hp hz
  have hreg : reg a h c (embed p) := ⟨hr,fun k => hp k.1⟩
  have hf : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ (stream (liftQ q)) (embed y) := by
    filter_upwards [embed.continuous.continuousAt.eventually ((reg_open a h c).eventually_mem hreg)]
      with y hy
    exact stream_smooth (hc.smooth _ hy)
  have he := e.restrict hi.1
  have hr' : dr v p = vr (liftQ q) (embed p) := by
    rw [dr,restrict_first hf.self_of_nhds he,embed_radial hi.1]
    rfl
  have hz' : dz v p = vz (liftQ q) (embed p) := by
    rw [dz,restrict_first hf.self_of_nhds he,embed_vertical]
    rfl
  have hrr : dr (dr v) p = vrr (liftQ q) (embed p) := by
    have h := restrict_second hf he (1,0) (1,0)
    rw [embed_radial hi.1] at h
    exact h
  have hrz : dr (dz v) p = vrz (liftQ q) (embed p) := by
    have h := restrict_second hf he (1,0) (0,1)
    rw [embed_radial hi.1,embed_vertical] at h
    exact h
  have hzz : dz (dz v) p = vzz (liftQ q) (embed p) := by
    have h := restrict_second hf he (0,1) (0,1)
    rw [embed_vertical] at h
    exact h
  have hk : numerator v p = K (liftQ q) (embed p) := by
    rw [numerator,hrr,hrz,hzz,hr',hz']
    rfl
  rw [kappa,hk,hz',hr']
  exact hn

/-- Positive downward curvature for all depths, point-source heights and
finite wall radii. A zero radius parameter denotes the infinite slab. -/
theorem riemann_nobili (a h c : ℝ) (u v : (ℝ × ℝ) → ℝ) (s : StokesStream u v a h c)
    (r z : ℝ) (hr : 0 < r) (hc : c = 0 ∨ r < c) (hz : 0 < z) (ht : z < h) :
    0 < dz v (r,z) ∧ 0 < numerator v (r,z) ∧ 0 < kappa v (r,z) :=
  s.signs (r,z) ⟨hr,by simpa [abs_of_pos hz] using ht,hc⟩ hz

/-- Every twice differentiable local graph of a streamline bends strictly
downward. In particular no interior point is an inflection point. -/
theorem no_inflections {a h c : ℝ} {u v : M → ℝ} (p : StokesStream u v a h c)
    {g g' : ℝ → ℝ} {r b s : ℝ}
    (hi : liquid h c (r,g r)) (hz : 0 < g r)
    (hl : ∀ᶠ t in 𝓝 r, v (t,g t) = s)
    (hg : ∀ᶠ t in 𝓝 r, HasDerivAt g (g' t) t) (hb : HasDerivAt g' b r) : b < 0 := by
  have hv := ((liquid_open h c).eventually_mem hi).mono (fun x hx => p.smooth x hx)
  have hd := level_identity hv hl hg hb
  obtain ⟨h₁,h₂,_⟩ := p.signs (r,g r) hi hz
  exact neg_of_mul_neg_left (hd.trans_lt (neg_neg_of_pos h₂)) (pow_pos h₁ 3).le

end Nobili
