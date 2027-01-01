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
import Mathlib.Tactic.LinearCombination

/-!
# Counting singularities using Gaussian area

The geometric hypotheses giving the center equations, the covering
estimates and backward isolation are explained in the book.
-/

open Filter TopologicalSpace
open scoped Topology

namespace RicciFlow.MeanCurvature

-- BEGIN READER strata_apex
theorem strata_apex (a b x z w H : ℝ) (hne : b ≠ a)
    (first : 2 * a * H + (x - z) = 0) (second : 2 * b * H + (x - w) = 0) :
    x = (b * z - a * w) / (b - a) := by
  apply (eq_div_iff (sub_ne_zero.mpr hne)).2
  linear_combination b * first - a * second
-- END READER strata_apex

-- BEGIN READER strata_axis
theorem strata_axis (a x z w H : ℝ)
    (first : 2 * a * H + (x - z) = 0) (second : 2 * a * H + (x - w) = 0) :
    w - z = 0 := by
  linarith
-- END READER strata_axis

-- BEGIN READER strata_turn
theorem strata_turn (h v a b : ℝ) (pos : 0 < h)
    (ode : h * (a + h) = 2) (diff : v * (a + h) + h * (b + v) = 0) :
    b + (1 + 2 / h ^ 2) * v = 0 := by
  field_simp
  linear_combination h * diff - v * ode
-- END READER strata_turn

-- BEGIN READER strata_square
theorem strata_square (h v a b : ℝ) (pos : 0 < h)
    (ode : h * (a + h) = 2) (diff : v * (a + h) + h * (b + v) = 0) :
    6 * v * a + 2 * h * b + (4 - 4 / h ^ 2) * (2 * h * v) = 0 := by
  field_simp
  linear_combination 2 * h * diff + 4 * v * ode
-- END READER strata_square

-- BEGIN READER strata_compare
theorem strata_compare (q c u v u' v' u'' v'' : ℝ)
    (left : u'' = -q * u) (right : v'' = -c * v) :
    (u'' * v + u' * v') - (u' * v' + u * v'') = (c - q) * u * v := by
  rw [left, right]
  ring
-- END READER strata_compare

-- BEGIN READER strata_window
theorem strata_window (f : ℕ → ℝ) (k m : ℕ) :
    (∑ i ∈ Finset.range m, f (k + i)) - (∑ i ∈ Finset.range m, f (k + 1 + i)) =
      f k - f (k + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_right_comm k 1 m,
      Nat.add_succ k m]
    linarith
-- END READER strata_window

-- BEGIN READER strata_budget
theorem strata_budget (p : ℕ → ℝ) (bad : Finset ℕ) (n : ℕ) (η : ℝ)
    (sub : bad ⊆ Finset.range n) (mono : Antitone p)
    (drop : ∀ k ∈ bad, η ≤ p k - p (k + 1)) :
    bad.card * η ≤ p 0 - p n := by
  calc
    _ = ∑ _k ∈ bad, η := by simp
    _ ≤ ∑ k ∈ bad, (p k - p (k + 1)) := Finset.sum_le_sum drop
    _ ≤ ∑ k ∈ Finset.range n, (p k - p (k + 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg sub fun k _ _ =>
        sub_nonneg.mpr (mono (Nat.le_succ k))
    _ = _ := Finset.sum_range_sub' p n
-- END READER strata_budget

-- BEGIN READER strata_children
theorem strata_children (g b C J V w : ℝ) (vpos : 0 < V)
    (jpos : 0 ≤ J) (wpos : 0 ≤ w) (good : g ≤ C * J) (bad : b ≤ C * V) :
    g * w + b * (w * (J / V)) ≤ (2 * C * J) * w := by
  calc
    _ ≤ C * J * w + C * V * (w * (J / V)) :=
      add_le_add (mul_le_mul_of_nonneg_right good wpos)
        (mul_le_mul_of_nonneg_right bad (mul_nonneg wpos (div_nonneg jpos vpos.le)))
    _ = _ := by field_simp; ring
-- END READER strata_children

-- BEGIN READER strata_level
theorem strata_level {α δ : Type*} [DecidableEq α]
    (s : Finset α) (t : Finset δ) (parent : δ → α) (u : α → ℝ) (v : δ → ℝ)
    (D : ℝ) (inside : ∀ i ∈ t, parent i ∈ s)
    (families : ∀ j ∈ s, ∑ i ∈ t with parent i = j, v i ≤ D * u j) :
    ∑ i ∈ t, v i ≤ D * ∑ j ∈ s, u j := by
  rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to inside v]
  exact Finset.sum_le_sum families
-- END READER strata_level

-- BEGIN READER strata_iterate
theorem strata_iterate (W : ℕ → ℝ) (D : ℝ) (pos : 0 ≤ D)
    (step : ∀ k, W (k + 1) ≤ D * W k) (n : ℕ) :
    W n ≤ D ^ n * W 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (step n).trans (mul_le_mul_of_nonneg_left ih pos)
-- END READER strata_iterate

-- BEGIN READER strata_leaves
theorem strata_leaves {α : Type*} (s : Finset α) (cost : α → ℕ) (Q : ℕ)
    (β : ℝ) (pos : 0 < β) (small : β ≤ 1) (budget : ∀ x ∈ s, cost x ≤ Q) :
    (s.card : ℝ) ≤ (∑ x ∈ s, β ^ cost x) / β ^ Q := by
  apply (le_div_iff₀ (pow_pos pos Q)).2
  calc
    _ = ∑ _x ∈ s, β ^ Q := by simp
    _ ≤ _ := Finset.sum_le_sum fun x hx =>
      pow_le_pow_of_le_one pos.le small (budget x hx)
-- END READER strata_leaves

-- BEGIN READER strata_growth
theorem strata_growth (M D d : ℝ) (n : ℕ) (mpos : 0 < M) (pos : 0 ≤ D)
    (choice : D ≤ M ^ d) : D ^ n ≤ (M ^ n) ^ d := by
  rw [← Real.rpow_natCast_mul mpos.le, mul_comm, Real.rpow_mul_natCast mpos.le]
  exact pow_le_pow_left₀ pos choice n
-- END READER strata_growth

-- BEGIN READER strata_interpolate
theorem strata_interpolate (M R r d : ℝ) (n : ℕ) (mpos : 0 < M)
    (rpos : 0 < r) (dpos : 0 ≤ d) (between : r ≤ R / M ^ n) :
    (M ^ (n + 1)) ^ d ≤ (M * R / r) ^ d := by
  apply Real.rpow_le_rpow (pow_pos mpos _).le _ dpos
  rw [pow_succ']
  apply (le_div_iff₀ rpos).2
  rw [mul_assoc, mul_comm _ r]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos mpos _)).1 between) mpos.le
-- END READER strata_interpolate

-- BEGIN READER strata_transfer
theorem strata_transfer (f : ℝ → ℕ → ℝ) (G : ℝ → ℝ) (h θ : ℝ)
    (bound : ∀ r, 0 < r → ∀ᶠ i in atTop, h ≤ f r i)
    (fixed : ∀ r, 0 < r → Tendsto (f r) atTop (𝓝 (G r)))
    (density : Tendsto G (𝓝[>] 0) (𝓝 θ)) : h ≤ θ := by
  apply ge_of_tendsto density
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact ge_of_tendsto (fixed r hr) (bound r hr)
-- END READER strata_transfer

-- BEGIN READER strata_ray
theorem strata_ray (a r d : ℝ) (ha : 0 < a) (hr : 0 < r) :
    (a * d) ^ 2 / (4 * r ^ 2) = d ^ 2 / (4 * (r / a) ^ 2) := by
  field_simp
-- END READER strata_ray

-- BEGIN READER strata_countable
theorem strata_countable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (t : X → ℝ) (isolated : ∀ x, ∃ U ∈ 𝓝 x, ∀ y ∈ U, t y ≤ t x → y = x) :
    Countable X := by
  have select : ∀ x, ∃ U : countableBasis X,
      x ∈ (U : Set X) ∧ ∀ y ∈ (U : Set X), t y ≤ t x → y = x := by
    intro x
    obtain ⟨V, hv, only⟩ := isolated x
    obtain ⟨U, hu, hx, sub⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp hv
    exact ⟨⟨U, hu⟩, hx, fun y hy => only y (sub hy)⟩
  choose U mem uniq using select
  apply Function.Injective.countable (f := U)
  intro x y h
  rcases le_total (t x) (t y) with hxy | hyx
  · exact uniq y x (h ▸ mem x) hxy
  · exact (uniq x y (h.symm ▸ mem y) hyx).symm
-- END READER strata_countable

/-- Count the values at local maxima. Only one local maximum for
each specified value is needed, and a maximum need not be strict. -/
-- BEGIN READER strata_values
theorem strata_values {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (t : X → ℝ) (S : Set ℝ)
    (peak : ∀ s : S, ∃ x, t x = s.val ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ U, t y ≤ t x) :
    Countable S := by
  choose x value maximal using peak
  have one : Function.Injective (fun p : Set.range x => t p.val) := by
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ h
    change t (x i) = t (x j) at h
    rw [value, value] at h
    have same : i = j := Subtype.ext h
    exact Subtype.ext (congrArg x same)
  have : Countable (Set.range x) := by
    apply strata_countable (fun p => -t p.val)
    rintro ⟨_, i, rfl⟩
    obtain ⟨U, hU, bound⟩ := maximal i
    refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt hU, ?_⟩
    intro q hq le
    exact one (le_antisymm (bound q.val hq) (neg_le_neg_iff.mp le))
  apply Function.Injective.countable (f := fun s => (⟨x s, s, rfl⟩ : Set.range x))
  intro i j h
  apply Subtype.ext
  exact (value i).symm.trans ((congrArg (fun p : Set.range x => t p.val) h).trans (value j))
-- END READER strata_values

end RicciFlow.MeanCurvature
