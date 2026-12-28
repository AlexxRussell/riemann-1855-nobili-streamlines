module

public import NobiliProofs.Slab.Reflection
public import NobiliProofs.Slab.Far
public import NobiliProofs.Slab.Axis
public import NobiliProofs.Field.Data

@[expose] public section

/-!
# The exact open-slab potential

Odd reflection through the plate, even reflection through the free
surface and absolute convergence of the paired image sum give all
the Green data. No existence or boundary regularity assumption remains.
-/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace Nobili.Images

theorem formula (a h r z : ℝ) :
    solution a h (r,z) = ∑' n : ℤ, (-1 : ℝ)^n *
      (1 / Real.sqrt (r^2 + (z - 2*(n:ℝ)*h - a)^2) -
       1 / Real.sqrt (r^2 + (z - 2*(n:ℝ)*h + a)^2)) := by
  refine tsum_congr fun n => ?_
  simp only [pair,Function.comp_apply,joined,charge,gap,square,loc]
  rw [show z-(2*(n:ℝ)*h+a)=z-2*(n:ℝ)*h-a by ring,
      show z-(2*(n:ℝ)*h+ -a)=z-2*(n:ℝ)*h+a by ring]

theorem green {a h : ℝ} (ha : 0 < a) (hah : a ≤ h) :
    GreenPotential (solution a h) a h 0 := by
  have hh := ha.trans_le hah
  refine ⟨ha,hah,le_rfl,fun r z hr _ _ => solution_smooth a hh hr,
    fun r z hr _ _ => solution_lap a hh hr z,fun r z _ _ _ => solution_odd a h r z,
    fun r hr _ => insulated a hh hr,fun hc => False.elim ((lt_irrefl _) hc),?_,?_⟩
  · refine ⟨1,one_pos,Or.inl rfl,remainder a h,?_,?_⟩
    · exact fun t z ht _ hz hz' => (remainder_profile ha hah ht ⟨hz,hz'⟩).smooth
    · exact fun r z _ _ hz hz' => source ha hah r ⟨hz,hz'⟩
  · intro b hb
    obtain ⟨D,hD,he⟩ := bounded ha hah hb
    exact ⟨D,hD,fun r z hr _ hz hz' => (he r z hr ⟨hz,hz'⟩).2⟩

theorem exists_slab (a h : ℝ) (ha : 0 < a) (hah : a ≤ h) :
    ∃ u : M → ℝ, GreenPotential u a h 0 ∧
    (∀ r z : ℝ, 0 < r →
      u (r,z) = ∑' n : ℤ, (-1 : ℝ) ^ n *
        (1 / Real.sqrt (r^2 + (z - 2*(n:ℝ)*h - a)^2) -
         1 / Real.sqrt (r^2 + (z - 2*(n:ℝ)*h + a)^2))) ∧
    ∀ b : ℝ, 0 < b → ∃ D : ℝ, 0 < D ∧ ∀ r z : ℝ,
      b ≤ r → 0 ≤ z → z ≤ h → |u (r,z)| ≤ D := by
  refine ⟨solution a h,green ha hah,fun r z _ => formula a h r z,?_⟩
  intro b hb
  obtain ⟨D,hD,he⟩ := bounded ha hah hb
  exact ⟨D,zero_lt_one.trans_le hD,fun r z hr hz hz' => (he r z hr ⟨hz,hz'⟩).1⟩

end Nobili.Images
