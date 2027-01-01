/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Estimates for the local scale of an almost regular flow

The geometric inputs are in the book. Here we prove the selection and summation
steps, a concentration argument for finite measures and a countability lemma.
We also check two rescaled cap equations, a weak limit and divergence of the cost.
The final estimates treat a fixed interval of Gaussian lags.
-/

open Filter MeasureTheory
open scoped Topology

namespace RicciFlow.MeanCurvature

-- BEGIN READER scale_quiet_interval
theorem scale_quiet_interval (G : ℕ → ℝ) (n : ℕ) (hn : 0 < n)
    (B : ℝ) (budget : G n - G 0 ≤ B) :
    ∃ k < n, G (k + 1) - G k ≤ B / n := by
  by_contra! bad
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (∑ _k ∈ Finset.range n, B / (n : ℝ)) <
      ∑ k ∈ Finset.range n, (G (k + 1) - G k) := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn.ne')
    intro k hk
    exact bad k (Finset.mem_range.mp hk)
  rw [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ pos.ne'] at h
  linarith
-- END READER scale_quiet_interval

-- BEGIN READER scale_flat_reading
theorem scale_flat_reading (a b : ℕ → ℝ) (A B : ℝ)
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (mono : ∀ᶠ i in atTop, a i ≤ b i)
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, b i - a i ≤ ε) : A = B := by
  have le := le_of_tendsto_of_tendsto ha hb mono
  by_contra ne
  have lt := lt_of_le_of_ne le ne
  have := le_of_tendsto (hb.sub ha) (small ((B - A) / 2) (by linarith))
  linarith
-- END READER scale_flat_reading

-- BEGIN READER scale_log_mass
theorem scale_log_mass {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (cost mass : α → ℝ) (C L : ℝ) (hL : 0 < L)
    (hc : Integrable cost μ) (hm : Integrable mass μ)
    (point : ∀ᵐ x ∂μ, L * mass x ≤ cost x)
    (total : (∫ x, cost x ∂μ) ≤ C) :
    (∫ x, mass x ∂μ) ≤ C / L := by
  apply (le_div_iff₀ hL).mpr
  rw [mul_comm, ← integral_const_mul]
  exact (integral_mono_ae (hm.const_mul L) hc point).trans total
-- END READER scale_log_mass

-- BEGIN READER scale_positive_piece
theorem scale_positive_piece (m C L : ℝ) (hL : 0 < L) (gap : C < L * m)
    (bad : ℝ) (bound : bad ≤ C / L) : 0 < m - bad := by
  have := (le_div_iff₀ hL).mp bound
  nlinarith
-- END READER scale_positive_piece

-- BEGIN READER scale_drop_stable
theorem scale_drop_stable (a b : ℕ → ℝ) (A B : ℝ) (η : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (small : Tendsto η atTop (𝓝 0)) (gap : A < B) :
    ∀ᶠ i in atTop, η i < b i - a i := by
  filter_upwards [small.eventually (gt_mem_nhds (by linarith : 0 < (B - A) / 2)),
    (hb.sub ha).eventually (lt_mem_nhds (by linarith : (B - A) / 2 < B - A))] with i hi hj
  exact lt_trans hi hj
-- END READER scale_drop_stable

-- BEGIN READER scale_overlap
theorem scale_overlap (a b : ℕ → ℝ) (n : ℕ) (cost B : ℝ)
    (next : ∀ j < n, b j ≤ a (j + 1))
    (lo : 0 ≤ a 0) (hi : a n ≤ B) (pay : ∀ j < n, cost ≤ b j - a j) :
    n * cost ≤ B := by
  have h : (∑ _j ∈ Finset.range n, cost) ≤
      ∑ j ∈ Finset.range n, (a (j + 1) - a j) := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    linarith [pay j hj', next j hj']
  rw [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  linarith
-- END READER scale_overlap

-- BEGIN READER scale_energy_sum
theorem scale_energy_sum {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (r : ι → ℝ) (F : ι → α → ℝ) (E : α → ℝ) (L N : ℝ)
    (hL : 0 ≤ L) (hf : ∀ i ∈ s, Integrable (F i) μ) (he : Integrable E μ)
    (each : ∀ i ∈ s, r i ^ 2 ≤ L * ∫ x, F i x ∂μ)
    (overlap : ∀ᵐ x ∂μ, ∑ i ∈ s, F i x ≤ N * E x) :
    ∑ i ∈ s, r i ^ 2 ≤ L * (N * ∫ x, E x ∂μ) := by
  refine (Finset.sum_le_sum each).trans ?_
  rw [← Finset.mul_sum, ← integral_finsetSum s hf]
  apply mul_le_mul_of_nonneg_left _ hL
  rw [← integral_const_mul]
  exact integral_mono_ae (integrable_finsetSum s hf) (he.const_mul N) overlap
-- END READER scale_energy_sum

-- BEGIN READER scale_ball_cost
theorem scale_ball_cost (r v K : ℝ) (hr : 0 < r) (volume : v ≤ K * r ^ 4) :
    4 * v / r ^ 2 ≤ 4 * K * r ^ 2 := by
  rw [div_le_iff₀ (by positivity : 0 < r ^ 2)]
  nlinarith
-- END READER scale_ball_cost

-- BEGIN READER scale_patch_area
theorem scale_patch_area (a v c r : ℝ) (hr : 0 < r)
    (area : c * r ^ 2 ≤ a) (bound : a ≤ 4 * r ^ 2 * v) :
    c / 4 ≤ v := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < r ^ 2)
  linarith
-- END READER scale_patch_area

-- BEGIN READER scale_disjoint_cost
theorem scale_disjoint_cost (s r : ℝ) (hs : 0 < s) (hr : r ≤ s / 4) :
    r + r / 2 < s - s / 2 := by
  linarith
-- END READER scale_disjoint_cost

-- BEGIN READER scale_finite_no_atoms
theorem scale_finite_no_atoms (a : ℕ → ℝ) (c M : ℝ) (hc : 0 < c)
    (bound : ∀ n, ∑ j ∈ Finset.range n, a j ≤ M) :
    ∃ j, a j < c := by
  by_contra! bad
  obtain ⟨n, hn⟩ := exists_nat_gt (M / c)
  have h := (div_lt_iff₀ hc).mp hn
  have lower : (∑ _ ∈ Finset.range n, c) ≤ ∑ j ∈ Finset.range n, a j :=
    Finset.sum_le_sum (fun j _ => bad j)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at lower
  linarith [bound n]
-- END READER scale_finite_no_atoms

-- BEGIN READER scale_right_isolated
theorem scale_right_isolated (S : Set ℝ)
    (right : ∀ t ∈ S, ∃ b > t, ∀ s ∈ S, t < s → b ≤ s) : S.Countable := by
  have pick (t : S) : ∃ q : ℚ, t.val < q ∧ ∀ s : S, t.val < s.val → (q : ℝ) < s.val := by
    obtain ⟨b, hb, free⟩ := right t.val t.property
    obtain ⟨q, hq, hqb⟩ := exists_rat_btwn hb
    exact ⟨q, hq, fun s hs => hqb.trans_le (free s.val s.property hs)⟩
  choose q hq using pick
  apply Set.countable_coe_iff.mp
  apply Function.Injective.countable (f := q)
  intro t s he
  rcases lt_trichotomy t.val s.val with h | h | h
  · have h' := (hq t).2 s h
    rw [he] at h'
    exact ((hq s).1.not_ge h'.le).elim
  · exact Subtype.ext h
  · have h' := (hq s).2 t h
    rw [← he] at h'
    exact ((hq t).1.not_ge h'.le).elim
-- END READER scale_right_isolated

-- BEGIN READER scale_countable_exceptions
theorem scale_countable_exceptions (T : ℕ → Set ℝ) (S : Set ℝ)
    (right : ∀ n t, t ∈ T n → ∃ b > t, ∀ s ∈ T n, t < s → b ≤ s)
    (cover : ∀ t ∈ S, ∃ n, t ∈ T n) : S.Countable := by
  refine (Set.countable_iUnion (fun n => scale_right_isolated (T n) (right n))).mono ?_
  intro t ht
  exact Set.mem_iUnion.mpr (cover t ht)
-- END READER scale_countable_exceptions

-- BEGIN READER scale_three_readings
theorem scale_three_readings (a b c d e f C L₁ L₂ : ℝ) (hc : 0 ≤ C)
    (left : b ≤ d) (right : c ≤ e) (step : L₁ ≤ L₂ + C * (f - a)) :
    L₁ + C * (a + b + c) ≤ L₂ + C * (d + e + f) := by
  nlinarith [mul_le_mul_of_nonneg_left left hc, mul_le_mul_of_nonneg_left right hc]
-- END READER scale_three_readings

-- BEGIN READER scale_tail_absorb
theorem scale_tail_absorb (M D A C L : ℝ)
    (near : M ≤ L + C * A + 1) (tail : L ≤ D + M / 2) :
    M ≤ 2 * (D + C * A + 1) := by
  linarith
-- END READER scale_tail_absorb

-- BEGIN READER scale_horizon
theorem scale_horizon (u v τ : ℝ) (hu : 0 < u) (advance : u ≤ 21 / 20 * v)
    (base : u / 10 ≤ τ) (top : τ ≤ u / 2) :
    u - τ + τ / 3 ≤ v ∧ 0 < τ / 3 ∧ τ / 3 ≤ u - τ := by
  constructor
  · linarith
  · constructor <;> linarith
-- END READER scale_horizon

/-- Translate a sphere by its marked north pole at time a², then divide
lengths by a² and time differences by a⁴. Here u is horizontal squared radius. -/
-- BEGIN READER scale_capEquation
theorem scale_capEquation (a u z s σ : ℝ) (ha : 0 < a) :
    (a ^ 2) ^ 2 * u + (a + a ^ 2 * z) ^ 2 =
        5 * a ^ 2 + σ * a ^ 4 - 4 * (a ^ 2 + a ^ 4 * s) ↔
      2 * z + a * (u + z ^ 2 + 4 * s - σ) = 0 := by
  rw [← sub_eq_zero]
  have h : (a ^ 2) ^ 2 * u + (a + a ^ 2 * z) ^ 2 -
      (5 * a ^ 2 + σ * a ^ 4 - 4 * (a ^ 2 + a ^ 4 * s)) =
      a ^ 3 * (2 * z + a * (u + z ^ 2 + 4 * s - σ)) := by ring
  rw [h, mul_eq_zero, or_iff_right (pow_ne_zero 3 ha.ne')]
-- END READER scale_capEquation

/-- The two north caps stay in a fixed ball. The vertical gap at each common
horizontal coordinate is positive and at most the small parameter. -/
-- BEGIN READER scale_capGap
theorem scale_capGap (a u s : ℝ) (ha : 0 < a) (small : a ≤ 1 / 4)
    (disk : u ∈ Set.Icc (0 : ℝ) 1) (time : |s| ≤ 1) :
    let D := 1 - a ^ 2 * (u + 4 * s)
    let z := (Real.sqrt D - 1) / a
    let w := (Real.sqrt (D + a ^ 2) - 1) / a
    |z| ≤ 3 * a ∧ |w| ≤ 3 * a ∧ 0 < w - z ∧ w - z ≤ a := by
  intro D z w
  obtain ⟨s₁, s₂⟩ := abs_le.mp time
  obtain ⟨d₁, d₂⟩ := disk
  have lo : -5 * a ^ 2 ≤ D - 1 := by
    dsimp [D]
    nlinarith [mul_le_mul_of_nonneg_left (show u + 4 * s ≤ 5 by linarith) (sq_nonneg a)]
  have hi : D + a ^ 2 - 1 ≤ 5 * a ^ 2 := by
    dsimp [D]
    nlinarith [mul_le_mul_of_nonneg_left (show -4 ≤ u + 4 * s by linarith) (sq_nonneg a)]
  have bound (d : ℝ) (h₁ : -5 * a ^ 2 ≤ d - 1) (h₂ : d - 1 ≤ 5 * a ^ 2) :
      3 / 4 ≤ Real.sqrt d ∧ Real.sqrt d ^ 2 = d ∧
      |(Real.sqrt d - 1) / a| ≤ 3 * a := by
    have hd : (3 / 4 : ℝ) ^ 2 ≤ d := by nlinarith
    have sq := Real.sq_sqrt (by linarith : 0 ≤ d)
    have r := (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4) (by linarith : 0 ≤ d)).mpr hd
    refine ⟨r, sq, ?_⟩
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, abs_le]
    constructor <;>
      nlinarith [mul_le_mul_of_nonneg_left r (sq_nonneg a)]
  obtain ⟨r₁, q₁, b₁⟩ := bound D lo (by linarith [sq_nonneg a])
  obtain ⟨r₂, q₂, b₂⟩ := bound (D + a ^ 2) (by linarith [sq_nonneg a]) hi
  have gap : 0 < Real.sqrt (D + a ^ 2) - Real.sqrt D := by
    nlinarith [sq_pos_of_pos ha]
  have upper : Real.sqrt (D + a ^ 2) - Real.sqrt D ≤ a * a := by
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ Real.sqrt (D + a ^ 2) + Real.sqrt D
      by linarith) gap.le]
  refine ⟨b₁, b₂, ?_, ?_⟩
  · dsimp [w, z]
    rw [← sub_div, sub_sub_sub_cancel_right]
    exact div_pos gap ha
  · dsimp [w, z]
    rw [← sub_div, sub_sub_sub_cancel_right, div_le_iff₀ ha]
    exact upper
-- END READER scale_capGap

/-- Weak convergence of the two graph integrals for a height test on a finite
base. The formulas for height and area are those of the shrinking spheres. -/
-- BEGIN READER scale_doubleGraph
theorem scale_doubleGraph {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (a : ℕ → ℝ) (small : Tendsto a atTop (𝓝 0)) (u q : X → ℝ) (φ : X → ℝ → ℝ)
    (trace : ∀ x, ContinuousAt (φ x) 0)
    (H : ℕ → ℝ → X → ℝ)
    (formula : ∀ i σ x,
      let d := 1 + a i ^ 2 * (q x + σ)
      H i σ x = φ x (a i * (q x + σ) / (1 + Real.sqrt d)) *
        Real.sqrt (1 + a i ^ 2 * u x / d))
    (meas : ∀ᶠ i in atTop, AEStronglyMeasurable (fun x => H i 0 x + H i 1 x) μ)
    (M : ℝ) (bound : ∀ᶠ i in atTop, ∀ᵐ x ∂μ, |H i 0 x + H i 1 x| ≤ M) :
    Tendsto (fun i => ∫ x, H i 0 x + H i 1 x ∂μ) atTop
      (𝓝 (2 * ∫ x, φ x 0 ∂μ)) := by
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) meas
    (by simpa only [Real.norm_eq_abs] using bound) (integrable_const M) ?_
  refine ae_of_all μ fun x => ?_
  have each (σ : ℝ) : Tendsto (fun i => H i σ x) atTop (𝓝 (φ x 0)) := by
    have d : Tendsto (fun i => 1 + a i ^ 2 * (q x + σ)) atTop (𝓝 1) := by
      simpa using (((small.pow 2).mul_const (q x + σ)).const_add 1)
    have z := (small.mul_const (q x + σ)).div (d.sqrt.const_add 1) (by simp)
    have arg := ((small.pow 2).mul_const (u x)).div d one_ne_zero
    have hz : Tendsto (fun i => a i * (q x + σ) /
        (1 + Real.sqrt (1 + a i ^ 2 * (q x + σ)))) atTop (𝓝 0) := by simpa using! z
    have hj := (arg.const_add 1).sqrt
    simp only [formula]
    simpa using! ((trace x).tendsto.comp hz).mul hj
  simpa only [two_mul] using (each 0).add (each 1)
-- END READER scale_doubleGraph

/-- A fixed lower bound for the mass of the caps and a vanishing upper bound
for the local radii force divergence of the inverse-square integrals. -/
-- BEGIN READER scale_capDivergence
theorem scale_capDivergence {X : Type*} [MeasurableSpace X] (μ : ℕ → Measure X)
    [∀ i, IsFiniteMeasure (μ i)] (r : ℕ → X → ℝ) (a : ℕ → ℝ)
    (small : Tendsto a atTop (𝓝 0)) (m : ℝ) (hm : 0 < m)
    (mass : ∀ i, m ≤ (μ i).real Set.univ)
    (radius : ∀ i, ∀ᵐ x ∂μ i, 0 < r i x ∧ r i x ≤ 2 * a i)
    (finite : ∀ i, Integrable (fun x => ((r i x) ^ 2)⁻¹) (μ i)) :
    Tendsto (fun i => ∫ x, ((r i x) ^ 2)⁻¹ ∂μ i) atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  have lim : Tendsto (fun i => (2 * a i) ^ 2 * max K 1) atTop (𝓝 0) := by
    simpa using (((small.const_mul 2).pow 2).mul_const (max K 1))
  filter_upwards [lim.eventually (gt_mem_nhds hm)] with i hi
  have hK := le_max_left K (1 : ℝ)
  have h : (∫ _ : X, (1 : ℝ) ∂μ i) ≤
      ∫ x, (2 * a i) ^ 2 * ((r i x) ^ 2)⁻¹ ∂μ i := by
    refine integral_mono_ae (integrable_const 1) ((finite i).const_mul _) ?_
    filter_upwards [radius i] with x hx
    rw [← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hx.1), one_mul]
    exact pow_le_pow_left₀ hx.1.le hx.2 2
  rw [integral_const, smul_eq_mul, mul_one, integral_const_mul] at h
  have lower := (mass i).trans h
  by_contra! bad
  exact hi.not_ge (lower.trans
    (mul_le_mul_of_nonneg_left (bad.le.trans hK) (sq_nonneg _)))
-- END READER scale_capDivergence

/-- Take a geometric progression with n steps of ratio m² and choose the
geometric midpoint of an interval with small increase. G takes a radius. -/
-- BEGIN READER scale_middleRadius
theorem scale_middleRadius (G : ℝ → ℝ) (n : ℕ) (hn : 0 < n)
    (m B : ℝ) (hm : 1 ≤ m) (budget : G (m ^ (2 * n)) - G 1 ≤ B) :
    ∃ R : ℝ, m ≤ R ∧ R ^ 2 ≤ m ^ (4 * n) ∧ G (m * R) - G (R / m) ≤ B / n := by
  have h := scale_quiet_interval (fun k => G (m ^ (2 * k))) n hn B (by simpa using budget)
  obtain ⟨k, hk, quiet⟩ := h
  have pos : 0 < m := lt_of_lt_of_le zero_lt_one hm
  refine ⟨m ^ (2 * k + 1), ?_, ?_, ?_⟩
  · simpa using pow_le_pow_right₀ hm (show 1 ≤ 2 * k + 1 by omega)
  · rw [← pow_mul]
    exact pow_le_pow_right₀ hm (by omega)
  · rw [show m * m ^ (2 * k + 1) = m ^ (2 * (k + 1)) by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ _ (2 * k + 1), mul_comm],
        pow_succ, mul_div_cancel_right₀ _ pos.ne']
    exact quiet
-- END READER scale_middleRadius

/-- In the intermediate length unit R, record the distance
in time to the second pole, window of observation lags, and energy bound. -/
-- BEGIN READER scale_middleBounds
theorem scale_middleBounds (L R T w J : ℝ) (hL : 2 ≤ L) (hR : 1 ≤ R)
    (width : R ^ 2 ≤ L) (far : 100 * L ^ 2 < T) (hw : 1 ≤ w) (hw' : w ≤ 2)
    (small : T * J ≤ 1 / L) :
    100 * L < T / R ^ 2 ∧ 0 < w * R ^ 2 ∧ w * R ^ 2 ≤ L ^ 2 ∧
      R ≤ L / R ∧ T / R ^ 2 * J ≤ 1 / (L * R ^ 2) := by
  have pos : 0 < R := by linarith
  have hp : 0 < L := by linarith
  have hsq : 0 < R ^ 2 := sq_pos_of_pos pos
  refine ⟨(lt_div_iff₀ hsq).mpr ?_, mul_pos (by linarith) hsq, ?_,
    (le_div_iff₀ pos).mpr (by rwa [← sq]), ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left width hp.le]
  · exact le_trans (mul_le_mul_of_nonneg_right hw' hsq.le) (by nlinarith)
  · rw [div_mul_eq_mul_div, ← div_div]
    exact div_le_div_of_nonneg_right small hsq.le
-- END READER scale_middleBounds

/-- A small drift cannot cancel a definite mean curvature. Here h is
a lower bound for the norm on one patch, z bounds the spatial distance to
the far pole, and the drift is bounded by z/(2(T-t)). -/
-- BEGIN READER scale_farDefect
theorem scale_farDefect (h H e z D T t : ℝ) (hh : 0 < h) (high : h ≤ H)
    (positive : 0 < T) (lag : T / 2 ≤ T - t) (center : z ≤ D * Real.sqrt T)
    (late : 2 * D ≤ h * Real.sqrt T)
    (triangle : H ≤ e + z / (2 * (T - t))) : h / 2 ≤ e := by
  have hd : z / (2 * (T - t)) ≤ h / 2 := by
    apply (div_le_iff₀ (by linarith : 0 < 2 * (T - t))).mpr
    calc
      z ≤ D * Real.sqrt T := center
      _ ≤ h / 2 * T := by
        nlinarith [mul_le_mul_of_nonneg_right late (Real.sqrt_nonneg T),
          congrArg (h * ·) (Real.sq_sqrt positive.le)]
      _ ≤ h / 2 * (2 * (T - t)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith
-- END READER scale_farDefect

/-- An energy integral over the high-increase set cannot tend to zero if
a patch with uniform lower bounds for mass, defect and weight is counted. -/
-- BEGIN READER scale_patchDefect
theorem scale_patchDefect {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (patch : Set X) (hp : MeasurableSet patch)
    (e W : X → ℝ) (m c h : ℝ) (hc : 0 ≤ c) (hh : 0 ≤ h)
    (mass : m ≤ μ.real patch)
    (area : ∀ᵐ x ∂μ, x ∈ patch → h / 2 ≤ e x ∧ c ≤ W x)
    (pos : ∀ᵐ x ∂μ, 0 ≤ W x) (fin : Integrable (fun x => e x ^ 2 * W x) μ) :
    m * ((h / 2) ^ 2 * c) ≤ ∫ x, e x ^ 2 * W x ∂μ := by
  have lower : (∫ _ in patch, (h / 2) ^ 2 * c ∂μ) ≤ ∫ x in patch, e x ^ 2 * W x ∂μ := by
    refine setIntegral_mono_on_ae (integrable_const _).integrableOn fin.integrableOn hp ?_
    filter_upwards [area] with x hx
    intro hy
    obtain ⟨he, hw⟩ := hx hy
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) he 2) hw hc (by positivity)
  calc
    _ ≤ μ.real patch * ((h / 2) ^ 2 * c) :=
      mul_le_mul_of_nonneg_right mass (by positivity)
    _ = ∫ _ in patch, (h / 2) ^ 2 * c ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ _ := lower.trans (setIntegral_le_integral fin
      (pos.mono (fun x hx => mul_nonneg (sq_nonneg _) hx)))
-- END READER scale_patchDefect



/-- Choose one fixed range of lags, with room at both ends, by using a
geometric partition in the original time variable. -/
-- BEGIN READER scale_bandRadius
theorem scale_bandRadius (G : ℝ → ℝ) (n : ℕ) (hn : 0 < n) (B : ℝ)
    (budget : G (n * 8 ^ n) - G n ≤ B) :
    ∃ R : ℝ, 0 < R ∧ 2 * n ≤ R ^ 2 ∧ 4 * R ^ 2 ≤ n * 8 ^ n ∧
      G (4 * R ^ 2) - G (R ^ 2 / 2) ≤ B / n := by
  obtain ⟨k, hk, small⟩ := scale_quiet_interval (fun k => G (n * 8 ^ k)) n hn B
    (by simpa using budget)
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  let R := Real.sqrt (2 * n * 8 ^ k)
  have identity : R ^ 2 = 2 * n * 8 ^ k := Real.sq_sqrt (by positivity)
  have left : R ^ 2 / 2 = n * 8 ^ k := by rw [identity]; ring
  have right : 4 * R ^ 2 = n * 8 ^ (k + 1) := by rw [identity, pow_succ]; ring
  refine ⟨R, Real.sqrt_pos.mpr (by positivity), ?_, ?_, ?_⟩
  · rw [identity]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  · rw [right]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) pos.le
  · rw [left, right]
    exact small
-- END READER scale_bandRadius

/-- The measure includes the Gaussian and logarithmic time. The quantity
f is the norm of the normalized shrinker defect on the integration region. -/
-- BEGIN READER scale_bandIntegral
theorem scale_bandIntegral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (f : X → ℝ) (M d : ℝ) (pos : 0 < M)
    (mass : μ.real Set.univ ≤ M) (hf : Integrable f μ)
    (hsq : Integrable (fun x => f x ^ 2) μ) (energy : (∫ x, f x ^ 2 ∂μ) ≤ d) :
    (∫ x, f x ∂μ) ≤ Real.sqrt (M * d) := by
  let I := ∫ x, f x ∂μ
  have bound : ∫ x, (2 * M * I) * f x ∂μ ≤
      ∫ x, M ^ 2 * f x ^ 2 + I ^ 2 ∂μ := by
    refine integral_mono (hf.const_mul _) ((hsq.const_mul _).add (integrable_const _)) ?_
    intro x
    change 2 * M * I * f x ≤ M ^ 2 * f x ^ 2 + I ^ 2
    nlinarith [sq_nonneg (M * f x - I)]
  rw [integral_add (hsq.const_mul _) (integrable_const _), integral_const_mul,
    integral_const_mul, integral_const, smul_eq_mul] at bound
  have b : I ^ 2 ≤ M * d := by
    apply le_of_mul_le_mul_left _ pos
    change 2 * M * I * I ≤ _ at bound
    nlinarith only [bound, mul_le_mul_of_nonneg_right mass (sq_nonneg I),
      mul_le_mul_of_nonneg_left energy (sq_nonneg M)]
  exact (le_abs_self I).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt b)
-- END READER scale_bandIntegral

/-- The spacetime variation identity for a compact test is supplied.
The right side is independent of the two observation times. -/
-- BEGIN READER scale_bandVariation
theorem scale_bandVariation {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (f g : X → ℝ) (M d A B u v : ℝ)
    (pos : 0 < M) (mass : μ.real Set.univ ≤ M) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hsq : Integrable (fun x => f x ^ 2) μ) (energy : (∫ x, f x ^ 2 ∂μ) ≤ d)
    (rate : ∀ᵐ x ∂μ, |g x| ≤ A * f x ^ 2 + B * f x)
    (variation : u - v = ∫ x, g x ∂μ) :
    |u - v| ≤ A * d + B * Real.sqrt (M * d) := by
  have b := scale_bandIntegral μ f M d pos mass hf hsq energy
  rw [variation]
  have t := integral_mono_ae hg.abs ((hsq.const_mul A).add (hf.const_mul B)) rate
  change (∫ x, |g x| ∂μ) ≤ ∫ x, A * f x ^ 2 + B * f x ∂μ at t
  rw [integral_add (hsq.const_mul A) (hf.const_mul B), integral_const_mul,
    integral_const_mul] at t
  exact (abs_integral_le_integral_abs).trans (t.trans
    (add_le_add (mul_le_mul_of_nonneg_left energy ha) (mul_le_mul_of_nonneg_left b hb)))
-- END READER scale_bandVariation

/-- The comparison is uniform in the choice of the second observation.
The reference observations may themselves vary along the sequence. -/
-- BEGIN READER scale_bandMoving
theorem scale_bandMoving (J : ℕ → ℝ → ℝ) (a d : ℕ → ℝ) (m A B M : ℝ)
    (one : Tendsto (fun i => J i (a i)) atTop (𝓝 m)) (drop : Tendsto d atTop (𝓝 0))
    (osc : ∀ᶠ i in atTop, ∀ v ∈ Set.Icc (1 / 2 : ℝ) 4,
      |J i v - J i (a i)| ≤ A * d i + B * Real.sqrt (M * d i))
    (v : ℕ → ℝ) (inBand : ∀ᶠ i in atTop, v i ∈ Set.Icc (1 / 2 : ℝ) 4) :
    Tendsto (fun i => J i (v i)) atTop (𝓝 m) := by
  have err : Tendsto (fun i => A * d i + B * Real.sqrt (M * d i)) atTop (𝓝 0) := by
    simpa using (drop.const_mul A).add ((drop.const_mul M).sqrt.const_mul B)
  have sub : Tendsto (fun i => J i (v i) - J i (a i)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ err
    filter_upwards [osc, inBand] with i ho he
    rw [Real.norm_eq_abs]
    exact ho (v i) he
  simpa using sub.add one
-- END READER scale_bandMoving


/-- Compare two Gaussian kernels on the earlier slice. The positive
constant c may be taken to be (4π)⁻¹. -/
-- BEGIN READER scale_bandKernel
theorem scale_bandKernel {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x y : V) (h c : ℝ) (hc : 0 < c) (hh : 2 ≤ h) (hy : ‖y‖ ≤ 8) :
    c / (h - 1) * Real.exp (-‖x - y‖ ^ 2 / (4 * (h - 1))) ≤
      2 * Real.exp 16 * (c / h * Real.exp (-‖x‖ ^ 2 / (4 * h))) := by
  have hp : 0 < h := by linarith
  have hq : 0 < h - 1 := by linarith
  have identity : h * ‖x - y‖ ^ 2 - (h - 1) * ‖x‖ ^ 2 + h * (h - 1) * ‖y‖ ^ 2 =
      ‖x - h • y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos hp]
    ring
  have exp : -‖x - y‖ ^ 2 / (4 * (h - 1)) ≤ 16 + -‖x‖ ^ 2 / (4 * h) := by
    have aux := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg y) hy 2) (mul_pos hp hq).le
    field_simp
    nlinarith only [identity, sq_nonneg ‖x - h • y‖, aux]
  have fac : c / (h - 1) ≤ 2 * (c / h) := by
    field_simp
    linarith
  have cmp := mul_le_mul fac (Real.exp_le_exp.mpr exp) (Real.exp_pos _).le
    (by positivity : 0 ≤ 2 * (c / h))
  rw [Real.exp_add] at cmp
  exact cmp.trans_eq (by ring)
-- END READER scale_bandKernel

/-- A single point of density one on the later slice supplies a lower
bound at the original pole. The integrands p and q are the two kernels. -/
-- BEGIN READER scale_bandMass
theorem scale_bandMass {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p q : X → ℝ) (hp : Integrable p μ) (hq : Integrable q μ)
    (later : 1 ≤ ∫ x, p x ∂μ) (cmp : ∀ᵐ x ∂μ, p x ≤ 2 * Real.exp 16 * q x) :
    Real.exp (-16) / 2 ≤ ∫ x, q x ∂μ := by
  have h := later.trans (integral_mono_ae hp (hq.const_mul _) cmp)
  rw [integral_const_mul] at h
  rw [Real.exp_neg]
  have pos := Real.exp_pos 16
  field_simp
  nlinarith
-- END READER scale_bandMass

/-- On a region of mass at least b a nonnegative loss of integral less
than b * a cannot have density at least a on all points of small scale. -/
-- BEGIN READER scale_bandWitness
theorem scale_bandWitness {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (s : Set X) (hs : MeasurableSet s)
    (r g : X → ℝ) (a b d : ℝ) (ha : 0 ≤ a) (mass : b ≤ μ.real s)
    (hg : Integrable g μ) (pos : 0 ≤ᵐ[μ] g)
    (small : ∀ᵐ x ∂μ, r x ≤ d → a ≤ g x) (cost : (∫ x, g x ∂μ) < b * a) :
    ∃ x ∈ s, d < r x := by
  by_contra! low
  have k : (∫ _ in s, a ∂μ) ≤ ∫ x in s, g x ∂μ := by
    refine integral_mono_ae (integrable_const _) hg.integrableOn ?_
    filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae small] with x hx h
    exact h (low x hx)
  rw [setIntegral_const, smul_eq_mul] at k
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right mass ha).trans
    (k.trans (setIntegral_le_integral hg pos)))) cost
-- END READER scale_bandWitness


end RicciFlow.MeanCurvature
