/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heat coordinates in full dimension

Analytic hypotheses are supplied by the mathematical argument. We verify
individual steps of the derivative and moment argument, the deduction from
finite orthogonal tests in a real inner product space and the last metric step.
-/

namespace RicciFlow.Bamler.HeatRigidity

open Filter Topology MeasureTheory
open scoped RealInnerProductSpace

/-- The Cauchy inequality of a positive quadratic form, including a zero diagonal. -/
-- BEGIN READER deficit_pair
theorem deficit_pair (a b c : ℝ) (h : ∀ x y : ℝ, 0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2) :
    b ^ 2 ≤ a * c := by
  have ha : 0 ≤ a := by simpa using h 1 0
  rcases ha.eq_or_lt with hz | hp
  · have hc : 0 ≤ c := by simpa using h 0 1
    have he := h (-(c + 1)) b
    rw [← hz] at he ⊢
    nlinarith only [he, sq_nonneg b, mul_nonneg hc (sq_nonneg b)]
  · apply le_of_mul_le_mul_left _ hp
    nlinarith only [h (-b) a]
-- END READER deficit_pair

/-- Convert an integral estimate and a uniform bound into a squared estimate. -/
-- BEGIN READER bounded_square
theorem bounded_square (u v C : ℝ) (hu : |u| ≤ C) (hv : |v| ≤ C) :
    (u - v) ^ 2 ≤ 2 * C * |u - v| := by
  have h := abs_sub u v
  have h' : |u - v| ≤ 2 * C := by linarith
  simpa only [← pow_two, sq_abs] using mul_le_mul_of_nonneg_right h' (abs_nonneg (u - v))
-- END READER bounded_square

/-- Control the price of replacing the square of an observed derivative. -/
-- BEGIN READER replace_square
theorem replace_square (u v C : ℝ) (hu : |u| ≤ C) (hv : |v| ≤ C) :
    |u ^ 2 - v ^ 2| ≤ 2 * C * |u - v| := by
  rw [sq_sub_sq, abs_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [abs_add_le u v]) (abs_nonneg _)
-- END READER replace_square

/-- Differentiating a weighted level of a finite branching system gives the next level. -/
-- BEGIN READER energy_step
theorem energy_step {W I : Type*} [Fintype W] [Fintype I] (m : ℕ)
    (A : W → ℝ → ℝ) (B : W → I → ℝ → ℝ) (s : ℝ)
    (h : ∀ w, HasDerivAt (A w) (2 * ∑ i, B w i s) s) :
    HasDerivAt (fun t => 2 ^ m * ∑ w, A w t)
      (2 ^ (m + 1) * ∑ w, ∑ i, B w i s) s := by
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun w _ => h w)
  simpa only [← Finset.mul_sum, pow_succ, mul_assoc] using hs.const_mul ((2 : ℝ) ^ m)
-- END READER energy_step

/-- The ratio used in comparing two Taylor remainders. -/
-- BEGIN READER kernel_ratio
theorem kernel_ratio (r s t : ℝ) (m : ℕ) (hr : 0 ≤ r) (hrs : r ≤ s)
    (hst : s ≤ t) (ht : 0 < t) :
    (s - r) ^ m ≤ (s / t) ^ m * (t - r) ^ m := by
  rw [← mul_pow, div_mul_eq_mul_div]
  apply pow_le_pow_left₀ (sub_nonneg.mpr hrs) _ m
  rw [le_div_iff₀ ht]
  nlinarith
-- END READER kernel_ratio

/-- A nonnegative remainder with the geometric bound must tend to zero. -/
-- BEGIN READER taylor_limit
theorem taylor_limit (q C A : ℝ) (S : ℕ → ℝ) (hq : 0 ≤ q) (hu : q < 1)
    (h : ∀ m, 0 ≤ A - S m) (hb : ∀ m, A - S m ≤ q ^ m * C) :
    Tendsto S atTop (𝓝 A) := by
  have ht : Tendsto (fun m : ℕ => q ^ m * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hu).mul_const C
  have lo : Tendsto (fun m : ℕ => A - q ^ m * C) atTop (𝓝 A) := by
    simpa using ht.const_sub A
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo tendsto_const_nhds
    (fun m => by linarith [hb m]) (fun m => by linarith [h m])
-- END READER taylor_limit

/-- The cancellation in the mixed moment recursion. -/
-- BEGIN READER moment_step
theorem moment_step (s x y a b : ℝ) (h : x = 2 * s * (a + b)) (hr : y = x - 2 * s * b) :
    y = 2 * s * a := by
  linarith
-- END READER moment_step

/-- Iterate the moment recursion along a word without exchanging any derivatives. -/
-- BEGIN READER word_moment
theorem word_moment {I : Type*} (M : List I → List I → ℝ) (c : ℝ)
    (h : ∀ u v i, M u (i :: v) = c * M (u ++ [i]) v) (u v : List I) :
    M u v = c ^ v.length * M (u ++ v) [] := by
  induction v generalizing u with
  | nil => simp
  | cons i v ih =>
    rw [h, ih, List.length_cons, pow_succ, List.append_assoc, List.singleton_append]
    ring
-- END READER word_moment

/-- A permutation cannot increase the correlation of a real vector with itself. -/
-- BEGIN READER perm_bound
theorem perm_bound {W : Type*} [Fintype W] (v : W → ℝ) (σ : Equiv.Perm W) :
    ∑ w, v w * v (σ w) ≤ ∑ w, (v w) ^ 2 := by
  have hp : ∑ w, (v (σ w)) ^ 2 = ∑ w, (v w) ^ 2 :=
    Equiv.sum_comp σ (fun w => v w ^ 2)
  have h : ∑ w, 2 * (v w * v (σ w)) ≤ ∑ w, (v w ^ 2 + v (σ w) ^ 2) :=
    Finset.sum_le_sum fun w _ => by nlinarith [sq_nonneg (v w - v (σ w))]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hp] at h
  linarith
-- END READER perm_bound

/-- Sum over the permutations in the ordered Hermite covariance formula. -/
-- BEGIN READER chaos_bound
theorem chaos_bound {W P : Type*} [Fintype W] [Fintype P] (v : W → ℝ)
    (σ : P → Equiv.Perm W) :
    ∑ p, ∑ w, v w * v (σ p w) ≤ (Fintype.card P : ℝ) * ∑ w, (v w) ^ 2 := by
  calc
    _ ≤ ∑ _p : P, ∑ w, v w ^ 2 :=
      Finset.sum_le_sum fun p _ => perm_bound v (σ p)
    _ = _ := by simp
-- END READER chaos_bound

variable {E : Type*} [NormedAddCommGroup E]

/-- A finite family of orthogonal tests detects a definite amount of the norm. -/
-- BEGIN READER detected_energy
theorem detected_energy [InnerProductSpace ℝ E] {I : Type*} [Fintype I] (u : E) (P : I → E)
    (ho : ∀ i j, i ≠ j → ⟪P i, P j⟫ = 0)
    (hn : ∀ i, ‖P i‖ ^ 2 ≤ ⟪u, P i⟫) :
    ‖u - ∑ i, P i‖ ^ 2 ≤ ‖u‖ ^ 2 - ∑ i, ⟪u, P i⟫ := by
  classical
  have h : ‖∑ i, P i‖ ^ 2 ≤ ∑ i, ⟪u, P i⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    apply Finset.sum_le_sum
    intro i _
    rw [inner_sum, Finset.sum_eq_single i, real_inner_self_eq_norm_sq]
    · exact hn i
    · exact fun j _ hj => ho i j (Ne.symm hj)
    · simp
  rw [norm_sub_sq_real, inner_sum]
  linarith
-- END READER detected_energy

/-- There is no unseen orthogonal component if the tests exhaust the energy. -/
-- BEGIN READER no_remainder
theorem no_remainder (u : E) (P : ℕ → E) (S : ℕ → ℝ)
    (hr : ∀ m, ‖u - P m‖ ^ 2 ≤ ‖u‖ ^ 2 - S m)
    (he : Tendsto S atTop (𝓝 (‖u‖ ^ 2))) :
    Tendsto P atTop (𝓝 u) := by
  have ht : Tendsto (fun m => ‖u - P m‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun m => sq_nonneg _) hr
    have hl := he.const_sub (‖u‖ ^ 2)
    rw [sub_self] at hl
    exact hl
  have ha : Tendsto (fun m => ‖u - P m‖) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using ht.sqrt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [norm_sub_rev u] using ha
-- END READER no_remainder

/-- The variance of an increment controlled by a bound on the energy. -/
-- BEGIN READER increment
theorem increment (s T L a b c : ℝ) (hm : c = a) (he : b - a ≤ 2 * (T - s) * L ^ 2) :
    b - 2 * c + a ≤ 2 * (T - s) * L ^ 2 := by
  linarith
-- END READER increment

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- A bounded probe that realizes the distance of the chosen pair. -/
-- BEGIN READER probe
theorem probe (x y : X) :
    ∃ f : X → ℝ, (∀ z, |f z| ≤ dist x y) ∧
      (∀ z w, |f z - f w| ≤ dist z w) ∧ f x - f y = dist x y := by
  refine ⟨fun z => min (dist z y) (dist x y), fun z => ?_, fun z w => ?_, ?_⟩
  · rw [abs_of_nonneg (le_min dist_nonneg dist_nonneg)]
    exact min_le_right _ _
  · have h : ∀ a b : X, min (dist a y) (dist x y) ≤
        dist a b + min (dist b y) (dist x y) := by
      intro a b
      rw [min_def (dist b y)]
      split
      · exact (min_le_left _ _).trans (dist_triangle a b y)
      · exact (min_le_right _ _).trans (le_add_of_nonneg_left dist_nonneg)
    have hr := h w z
    rw [dist_comm w z] at hr
    exact abs_sub_le_iff.mpr ⟨by linarith [h z w], by linarith⟩
  · simp
-- END READER probe

/-- Full support extends each factorization separately to the whole slice. -/
-- BEGIN READER everywhere
theorem everywhere [MeasurableSpace X] (μ : Measure X)
    [μ.IsOpenPosMeasure] (F : X → Y) (f : X → ℝ) (g : Y → ℝ) (hF : Continuous F)
    (hf : Continuous f) (hg : Continuous g) (h : f =ᵐ[μ] g ∘ F) :
    f = g ∘ F := by
  exact Measure.eq_of_ae_eq h hf (hg.comp hF)
-- END READER everywhere

/-- Factorization of every bounded reading with the same Lipschitz bound
precludes any shortening by the coordinate map. -/
-- BEGIN READER reverse_distance
theorem reverse_distance (F : X → Y)
    (h : ∀ f : X → ℝ, (∃ B, ∀ z, |f z| ≤ B) → (∀ z w, |f z - f w| ≤ dist z w) →
      ∃ g : Y → ℝ, (∀ z w, |g z - g w| ≤ dist z w) ∧ f = g ∘ F)
    (x y : X) : dist x y ≤ dist (F x) (F y) := by
  obtain ⟨f, hb, hl, he⟩ := probe x y
  obtain ⟨g, hg, heq⟩ := h f ⟨_, hb⟩ hl
  rw [heq] at he
  exact he ▸ (le_abs_self (g (F x) - g (F y))).trans (hg (F x) (F y))
-- END READER reverse_distance

end RicciFlow.Bamler.HeatRigidity
