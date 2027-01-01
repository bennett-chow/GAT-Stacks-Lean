/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inverse-square cost and stationary blow-up limits

These results check the radial calculation, scale bookkeeping, counting,
integration, and selection steps. Stationarity, regularity, the geometric
area estimates and the packing theorem are supplied in the book.
-/

open Filter MeasureTheory
open scoped Topology

namespace RicciFlow.MeanCurvature

-- BEGIN READER minimal_radial
theorem minimal_radial (d b tang normal : ℝ) (hd : 0 < d) (hb : 0 < b)
    (split : tang + normal = d ^ 2) :
    2 * (1 / d ^ 2 - 1 / b ^ 2) - 2 * tang / d ^ 4 =
      2 * normal / d ^ 4 - 2 / b ^ 2 := by
  rw [show tang = d ^ 2 - normal by linarith]
  field_simp
  ring
-- END READER minimal_radial

-- BEGIN READER minimal_ratio
theorem minimal_ratio (a b A B I : ℝ)
    (stationary : 2 * (1 / a ^ 2 - 1 / b ^ 2) * A +
      2 * I - 2 / b ^ 2 * (B - A) = 0) :
    B / b ^ 2 - A / a ^ 2 = I := by
  simp only [div_eq_mul_inv] at stationary ⊢
  linarith
-- END READER minimal_ratio

-- BEGIN READER minimal_pair
theorem minimal_pair (h R : ℝ) (hR : 0 < R) (hh : 0 ≤ h) (meet : h < R) :
    1 < (R ^ 2 + (R ^ 2 - h ^ 2)) / R ^ 2 := by
  apply (lt_div_iff₀ (by positivity : 0 < R ^ 2)).2
  nlinarith [mul_pos (sub_pos.mpr meet) (by linarith : 0 < R + h)]
-- END READER minimal_pair

-- BEGIN READER minimal_area
theorem minimal_area (m A J e : ℝ) (he : 0 < e) (small : e ≤ 1) (ha : 0 < A)
    (jac : 1 - e / 4 ≤ J) (project : J * m ≤ A) :
    m < (1 + e) * A := by
  have hj : 0 < J := by linarith
  have h : 1 < J * (1 + e) := by
    nlinarith [mul_le_mul_of_nonneg_right jac (by linarith : 0 ≤ 1 + e)]
  apply lt_of_mul_lt_mul_left _ hj.le
  nlinarith [mul_lt_mul_of_pos_right h ha]
-- END READER minimal_area

-- BEGIN READER minimal_anchor
theorem minimal_anchor (r d D R : ℝ) (lip : r ≤ D + d)
    (inside : d < R) (base : D ≤ R) : r ≤ 2 * R := by
  linarith
-- END READER minimal_anchor

-- BEGIN READER minimal_weight
theorem minimal_weight (r R w : ℝ) (hr : 0 < r) (hR : 0 < R)
    (bound : w ≤ 1 / R ^ 2) (outside : 2 * R < r → w = 0) :
    3 * w ≤ 4 * (min (4 / r ^ 2) (1 / R ^ 2) -
      min (4 / r ^ 2) (1 / (2 * R) ^ 2)) := by
  have quarter : 1 / (2 * R) ^ 2 = (1 / R ^ 2) / 4 := by ring
  rw [quarter]
  have hp : 0 < 1 / R ^ 2 := by positivity
  by_cases h : 2 * R < r
  · rw [outside h]
    have hmin := min_le_min_left (4 / r ^ 2) (show 1 / R ^ 2 / 4 ≤ 1 / R ^ 2 by linarith)
    linarith
  · have hs : 1 / R ^ 2 ≤ 4 / r ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (show 0 ≤ 2 * R - r by linarith) (by positivity : 0 ≤ 2 * R + r)]
    rw [min_eq_right hs, min_eq_right (by linarith : 1 / R ^ 2 / 4 ≤ 4 / r ^ 2)]
    linarith
-- END READER minimal_weight

-- BEGIN READER minimal_nested
theorem minimal_nested (n : ℕ) (r : ℝ) (R w : ℕ → ℝ)
    (hr : 0 < r) (hR : ∀ k, 0 < R k) (dbl : ∀ k, R (k + 1) = 2 * R k)
    (bound : ∀ k < n, w k ≤ 1 / (R k) ^ 2)
    (outside : ∀ k < n, 2 * R k < r → w k = 0) :
    3 * ∑ k ∈ Finset.range n, w k ≤ 16 / r ^ 2 := by
  let V (k : ℕ) := min (4 / r ^ 2) (1 / (R k) ^ 2)
  have h : ∑ k ∈ Finset.range n, 3 * w k ≤
      ∑ k ∈ Finset.range n, 4 * (V k - V (k + 1)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have h' := Finset.mem_range.mp hk
    dsimp [V]
    rw [dbl]
    exact minimal_weight r (R k) (w k) hr (hR k) (bound k h') (outside k h')
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub'] at h
  have pos : 0 ≤ V n := le_min (by positivity) (by positivity)
  have top : V 0 ≤ 4 / r ^ 2 := min_le_left _ _
  rw [show 16 / r ^ 2 = 4 * (4 / r ^ 2) by ring]
  linarith
-- END READER minimal_nested

-- BEGIN READER minimal_slice
theorem minimal_slice {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (m : ℝ) (r : X → ℝ) (R : ℕ → ℝ) (w : ℕ → X → ℝ)
    (hr : ∀ᵐ x ∂μ, 0 < r x) (hR : ∀ k, 0 < R k) (dbl : ∀ k, R (k + 1) = 2 * R k)
    (bound : ∀ᵐ x ∂μ, ∀ k < n, w k x ≤ 1 / (R k) ^ 2)
    (outside : ∀ᵐ x ∂μ, ∀ k < n, 2 * R k < r x → w k x = 0)
    (each : ∀ k < n, m ≤ ∫ x, w k x ∂μ)
    (hw : ∀ k < n, Integrable (w k) μ)
    (hi : Integrable (fun x => 1 / (r x) ^ 2) μ) :
    3 * n * m ≤ 16 * ∫ x, 1 / (r x) ^ 2 ∂μ := by
  have h : ∑ _k ∈ Finset.range n, m ≤ ∑ k ∈ Finset.range n, ∫ x, w k x ∂μ :=
    Finset.sum_le_sum fun k hk => each k (Finset.mem_range.mp hk)
  have hwi : ∀ k ∈ Finset.range n, Integrable (w k) μ :=
    fun k hk => hw k (Finset.mem_range.mp hk)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← integral_finsetSum _ hwi] at h
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 3)).trans ?_
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_mono_ae ((integrable_finsetSum _ hwi).const_mul _) (hi.const_mul _)
  filter_upwards [hr, bound, outside] with x hx hb ho
  convert minimal_nested n (r x) R (fun k => w k x) hx hR dbl hb ho using 1
  ring
-- END READER minimal_slice

-- BEGIN READER minimal_time
theorem minimal_time {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (F : ℕ → X → ℝ) (b C : ℝ) (hb : 0 ≤ b)
    (hi : ∀ i, Integrable (F i) μ) (hp : ∀ i, ∀ᵐ x ∂μ, 0 ≤ F i x)
    (lower : ∀ᵐ x ∂μ, ∀ᶠ i in atTop, b ≤ F i x)
    (upper : ∀ᶠ i in atTop, ∫ x, F i x ∂μ ≤ C) : b ≤ C := by
  let G (i : ℕ) (x : X) := min (F i x) b
  have hc : Continuous (fun x : ℝ => min x b) := continuous_id.min continuous_const
  have hm (i : ℕ) : AEStronglyMeasurable (G i) μ :=
    hc.comp_aestronglyMeasurable (hi i).aestronglyMeasurable
  have hdom (i : ℕ) : ∀ᵐ x ∂μ, ‖G i x‖ ≤ b := by
    filter_upwards [hp i] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ G i x from le_min hx hb)]
    exact min_le_right _ _
  have lim : ∀ᵐ x ∂μ, Tendsto (fun i => G i x) atTop (𝓝 b) := by
    filter_upwards [lower] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with i hi'
    exact (min_eq_right hi').symm
  have h := tendsto_integral_of_dominated_convergence (fun _ : X => b) hm
    (integrable_const b) hdom lim
  have q : ∀ᶠ i in atTop, (∫ x, G i x ∂μ) ≤ C := by
    filter_upwards [upper] with i hC
    exact (integral_mono ((integrable_const b).mono' (hm i) (hdom i))
      (hi i) (fun _ => min_le_left _ _)).trans hC
  simpa using le_of_tendsto h q
-- END READER minimal_time

-- BEGIN READER minimal_contradiction
theorem minimal_contradiction {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (F : ℕ → ℕ → X → ℝ) (m C : ℝ) (hm : 0 < m)
    (hi : ∀ n i, Integrable (F n i) μ) (hp : ∀ n i, ∀ᵐ x ∂μ, 0 ≤ F n i x)
    (lower : ∀ n, ∀ᵐ x ∂μ, ∀ᶠ i in atTop, 3 * n * m ≤ 16 * F n i x)
    (upper : ∀ n, ∀ᶠ i in atTop, ∫ x, F n i x ∂μ ≤ C) : False := by
  obtain ⟨n, hn⟩ := exists_nat_gt (16 * C / (3 * m))
  have h := minimal_time μ (F n) (3 * n * m / 16) C (by positivity) (hi n) (hp n)
    (by
      filter_upwards [lower n] with x hx
      filter_upwards [hx] with i h
      linarith) (upper n)
  linarith [(div_lt_iff₀ (by positivity : 0 < 3 * m)).mp hn]
-- END READER minimal_contradiction

-- BEGIN READER minimal_parabolic
theorem minimal_parabolic (r R A : ℝ) (hr : 0 < r) (hR : 0 < R) :
    (1 / (r / R) ^ 2) * (A / R ^ 2) = (1 / r ^ 2) * A := by
  field_simp
-- END READER minimal_parabolic

-- BEGIN READER minimal_face
theorem minimal_face (s u R : ℝ) (hu : 0 ≤ u)
    (lo : -2 ≤ s) (hi : s ≤ -1) :
    -(2 * R ^ 2) ≤ R ^ 2 * s ∧ R ^ 2 * s ≤ u - R ^ 2 := by
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left lo (sq_nonneg R)]
  · nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg R)]
-- END READER minimal_face

-- BEGIN READER minimal_anchorShift
theorem minimal_anchorShift (p x b L R : ℝ) (hL : 0 < L) (hR : 0 < R) :
    (L * (x - p) - b) / R = (L / R) * (x - (p + b / L)) := by
  field_simp
  ring
-- END READER minimal_anchorShift

-- BEGIN READER minimal_diagonal
theorem minimal_diagonal (L R : ℕ → ℝ) (P : ℕ → ℕ → Prop)
    (hL : Tendsto L atTop atTop) (hR : ∀ j, 0 < R j)
    (ready : ∀ j, ∀ᶠ i in atTop, P j i) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ j, P j (k j)) ∧
      Tendsto (fun j => L (k j) / R j) atTop atTop := by
  have pick (j l : ℕ) : ∃ i, l < i ∧ P j i ∧ (j : ℝ) ≤ L i / R j := by
    apply Eventually.exists (f := atTop)
    filter_upwards [eventually_gt_atTop l, ready j,
      hL.eventually (eventually_ge_atTop ((j : ℝ) * R j))] with i hi hj h
    exact ⟨hi, hj, (le_div_iff₀ (hR j)).2 h⟩
  choose next hn using pick
  let k (j : ℕ) := Nat.rec (motive := fun _ => ℕ) (next 0 0) (fun n i => next (n + 1) i) j
  have spec (j : ℕ) : P j (k j) ∧ (j : ℝ) ≤ L (k j) / R j := by
    cases j with
    | zero => exact (hn 0 0).2
    | succ j => exact (hn (j + 1) (k j)).2
  refine ⟨k, strictMono_nat_of_lt_succ (fun j => (hn (j + 1) (k j)).1),
    fun j => (spec j).1, tendsto_atTop.2 ?_⟩
  intro b
  obtain ⟨j, hj⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop j] with n hn'
  exact hj.le.trans ((Nat.cast_le.mpr hn').trans (spec n).2)
-- END READER minimal_diagonal

-- BEGIN READER minimal_dense
theorem minimal_dense (A B a b K ε : ℝ) (h₁ : |A - a| ≤ K * ε)
    (h₂ : |B - b| ≤ K * ε) (h₃ : |a - b| ≤ ε) :
    |A - B| ≤ (2 * K + 1) * ε := by
  rw [abs_le] at *
  constructor <;> linarith
-- END READER minimal_dense

-- BEGIN READER minimal_unit
theorem minimal_unit (k : ℕ) (A : ℝ) (hA : 0 < A)
    (excess : 1 < k) (unit : (k : ℝ) * A = A) : False := by
  have h : (1 : ℝ) < k := by exact_mod_cast excess
  linarith [mul_lt_mul_of_pos_right h hA]
-- END READER minimal_unit

end RicciFlow.MeanCurvature
