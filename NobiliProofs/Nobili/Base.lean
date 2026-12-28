module

public import NobiliProofs.Nobili.Defs

@[expose] public section

/-! Geometry and epigraph estimates for a positive harmonic line potential. -/

open Filter Topology Set
noncomputable section
namespace Nobili

def body (a h c : ℝ) (P : E) : Prop := seg a P ∨ reg a h c P

open Classical in
def value (H : E → ℝ) (a : ℝ) (P : E) : ℝ := if seg a P then 0 else cost H P

def mean (x y : ℝ) : ℝ := (x + y) / 2

variable {a h c ε k u v : ℝ} {P Q : E} {H : E → ℝ}

@[simp] theorem line_zero (P : E) (i : Axis) : line P i 0 = P := by simp [line]

theorem line_cont (P : E) (i : Axis) : Continuous (line P i) := by
  unfold line
  exact continuous_const.add (continuous_id.smul continuous_const)

theorem mid_cont : Continuous (fun z : E × E => mid z.1 z.2) := by
  unfold mid
  fun_prop

theorem mid_rad (P Q : E) : ‖(mid P Q).1‖ ≤ mean ‖P.1‖ ‖Q.1‖ := by
  change ‖(2 : ℝ)⁻¹ • (P.1 + Q.1)‖ ≤ (‖P.1‖ + ‖Q.1‖) / 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)]
  linarith [norm_add_le P.1 Q.1]

theorem mid_height (P Q : E) : |(mid P Q).2| ≤ mean |P.2| |Q.2| := by
  change |(2 : ℝ)⁻¹ • (P.2 + Q.2)| ≤ (|P.2| + |Q.2|) / 2
  rw [smul_eq_mul, abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)]
  linarith [abs_add_le P.2 Q.2]

theorem mid_comm (P Q : E) : mid P Q = mid Q P := by simp only [mid, add_comm P Q]

theorem seg_closed (a : ℝ) : IsClosed {P : E | seg a P} :=
  (isClosed_eq continuous_fst continuous_const).inter
    (isClosed_le continuous_snd.abs continuous_const)

theorem inner_open (h c : ℝ) : IsOpen {P : E | innerCyl h c P} := by
  by_cases hc : c = 0
  · simpa only [innerCyl, hc, true_or, and_true] using
      (isOpen_lt (continuous_snd.abs : Continuous fun P : E => |P.2|) (continuous_const (y := h)))
  · simp only [innerCyl, hc, false_or]
    exact (isOpen_lt (continuous_snd.abs : Continuous fun P : E => |P.2|) (continuous_const (y := h))).inter
        (isOpen_lt continuous_fst.norm (continuous_const (y := c)))

theorem reg_open (a h c : ℝ) : IsOpen {P : E | reg a h c P} :=
  (inner_open h c).inter (seg_closed a).isOpen_compl

theorem mid_seg (p : seg a P) (q : seg a Q) : seg a (mid P Q) := by
  constructor
  · change (2 : ℝ)⁻¹ • (P.1 + Q.1) = 0
    simp [p.1, q.1]
  · exact (mid_height P Q).trans (by unfold mean; linarith [p.2, q.2])

theorem body.bound_z (b : body a h c P) (t : a ≤ h) : |P.2| ≤ h :=
  b.elim (fun hs => hs.2.trans t) (fun hr => hr.1.1.le)

theorem body.bound_r (b : body a h c P) (hc : 0 ≤ c) (hne : c ≠ 0) : ‖P.1‖ < c := by
  rcases b with hs | hr
  · simpa [hs.1] using (lt_of_le_of_ne hc (Ne.symm hne))
  · exact hr.1.2.resolve_left hne

theorem mid_body (p : Profile H a h c) (x : body a h c P) (y : body a h c Q) :
    body a h c (mid P Q) := by
  by_cases hS : seg a (mid P Q)
  · exact Or.inl hS
  refine Or.inr ⟨⟨(mid_height P Q).trans_lt ?_, ?_⟩, hS⟩
  · have xz := x.bound_z p.top
    have yz := y.bound_z p.top
    unfold mean
    rcases x with hx | hx
    · rcases y with hy | hy
      · exact (hS (mid_seg hx hy)).elim
      · linarith [hy.1.1]
    · linarith [hx.1.1]
  · by_cases hc : c = 0
    · exact Or.inl hc
    · exact Or.inr ((mid_rad P Q).trans_lt (by
        unfold mean
        linarith [x.bound_r p.wall hc, y.bound_r p.wall hc]))

theorem value_seg (H : E → ℝ) (p : seg a P) : value H a P = 0 := by
  simp [value, p]

theorem value_reg (H : E → ℝ) (p : reg a h c P) : value H a P = cost H P := by
  simp [value, p.2]

theorem value_nonneg (H : E → ℝ) (a : ℝ) (P : E) : 0 ≤ value H a P := by
  unfold value cost
  split
  · exact le_rfl
  · positivity

theorem cost_pos (hp : 0 < H P) : 0 < cost H P :=
  inv_pos.mpr (Real.sqrt_pos.mpr hp)

theorem cost_sq (hp : 0 < H P) : cost H P ^ 2 * H P = 1 := by
  unfold cost
  rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

theorem cost_le (hp : 0 < H P) (hu : 0 ≤ u) :
    cost H P ≤ u ↔ 1 ≤ u ^ 2 * H P := by
  rw [← cost_sq hp, mul_le_mul_iff_left₀ hp, sq_le_sq₀ (cost_pos hp).le hu]

theorem value_epi (p : Profile H a h c) (b : body a h c P) :
    epi H a P (value H a P) := by
  refine ⟨value_nonneg H a P, ?_⟩
  rcases b with hs | hr
  · exact Or.inl hs
  · exact Or.inr (by rw [value_reg H hr, cost_sq (p.pos P hr)])

theorem epi.body_mem (e : epi H a P u) (p : Profile H a h c) : body a h c P := by
  by_cases hs : seg a P
  · exact Or.inl hs
  refine Or.inr ⟨?_, hs⟩
  by_contra hi
  have he := e.2.resolve_left hs
  rw [p.outer P hi hs, mul_zero] at he
  exact one_ne_zero (le_antisymm he zero_le_one)

theorem epi.minimal (e : epi H a P u) (p : Profile H a h c) : value H a P ≤ u := by
  rcases e.body_mem p with hs | hr
  · rw [value_seg H hs]
    exact e.1
  · rw [value_reg H hr]
    exact (cost_le (p.pos P hr) e.1).mpr (e.2.resolve_left hr.2)

theorem epi.radius (e : epi H a P u) (p : Profile H a h c) : ‖P.1‖ ≤ u := by
  rcases e.body_mem p with hs | hr
  · simpa [hs.1] using e.1
  · apply (sq_le_sq₀ (norm_nonneg P.1) e.1).mp
    exact (mul_le_mul_iff_left₀ (p.pos P hr)).mp
      ((p.majorant P hr).trans (e.2.resolve_left hr.2))

theorem epi.vertical (e : epi H a P u) (p : Profile H a h c) (hk : 1 ≤ k)
    (hg : ∀ X, reg a h c X → (max 0 (|X.2| - a)) ^ 2 * H X ≤ k ^ 2) :
    |P.2| ≤ a + k * u := by
  have hk' : 0 ≤ k := zero_le_one.trans hk
  have hku := mul_nonneg hk' e.1
  rcases e.body_mem p with hs | hr
  · exact hs.2.trans (le_add_of_nonneg_right hku)
  · suffices max 0 (|P.2| - a) ≤ k * u from sub_le_iff_le_add'.mp ((le_max_right _ _).trans this)
    apply (sq_le_sq₀ (le_max_left _ _) hku).mp
    apply (mul_le_mul_iff_left₀ (p.pos P hr)).mp
    refine (hg P hr).trans ?_
    rw [mul_pow, mul_assoc]
    exact le_mul_of_one_le_right (sq_nonneg _) (e.2.resolve_left hr.2)

end Nobili
