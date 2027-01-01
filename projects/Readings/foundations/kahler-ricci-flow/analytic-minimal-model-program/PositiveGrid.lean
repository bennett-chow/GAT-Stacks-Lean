/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.RegularTimeStep
import RicciFlow.Analysis.Elliptic.PoleMaximum

/-! # Comparison on a finite positive-time interval -/

open Real Set

namespace Complex

variable {X : Type*} [TopologicalSpace X] {F D : ℝ × X → ℝ}
  {ℓ : X → ℝ} {n N : ℕ} {b M l T h δ c σ d η E : ℝ}
  {τ : ℕ → ℝ} {v : ℕ → X → ℝ}

/-- The regularity of the specified solution that enters consistency.
The derivative need only be continuous at positive proper times. -/
structure HasRegularTimes (b : ℝ) (F D : ℝ × X → ℝ) : Prop where
  values : ContinuousOn F (Ioo 0 b ×ˢ univ)
  speeds : ContinuousOn D (Ioo 0 b ×ˢ univ)
  deriv : ∀ t ∈ Ioo 0 b, ∀ x, HasDerivAt (fun s => F (s, x)) (D (t, x)) t

/-- Smooth numerical nodes on a positive tail. The time origin for
all comparisons on this tail is the same node τ 0. -/
structure IsRegularGrid (n : ℕ) (b M : ℝ) (F D : ℝ × X → ℝ) (ℓ : X → ℝ)
    (N : ℕ) (τ : ℕ → ℝ) (v : ℕ → X → ℝ) : Prop where
  continuous : ∀ j ≤ N, Continuous (v j)
  bound : ∀ j ≤ N, ∀ x, |v j x| ≤ M
  step : ∀ j < N, HasRegularTimeStep n b (τ 0) (τ j) (τ (j + 1)) F D ℓ (v j) (v (j + 1))

/-- Estimate the signed gap through every step. The derivative modulus
is required only on one superlevel set of the pole, independent of N. -/
theorem IsRegularGrid.comparison (grid : IsRegularGrid n b M F D ℓ N τ v)
    (smooth : HasRegularTimes b F D) (bounded : ∀ s ∈ Ioo 0 b, ∀ x, |F (s, x)| ≤ M)
    (pole : Continuous ℓ) (neg : ∀ x, ℓ x ≤ 0) (compact : ∀ r, IsCompact {x | r ≤ ℓ x})
    (start : ∀ x, |v 0 x - F (τ 0, x)| ≤ E) (e0 : 0 ≤ E)
    (sign : σ = 1 ∨ σ = -1) (hd : 0 < d) (hc : 0 < c) (cap : c ≤ 2)
    (scale : d = σ * (c - 1)) (cost : d * M ≤ η) (rate : σ * (2 * n * Real.log c) ≤ η)
    (he : 0 < η) (hl : 0 < l) (ht : T < b)
    (range : ∀ j ≤ N, comparisonTime (τ 0) c (τ j) ∈ Icc l T)
    (mesh : ∀ j < N, τ j < τ (j + 1) ∧ τ (j + 1) - τ j < c * δ)
    (osc : ∀ t ∈ Icc l T, ∀ x ∈ {x | -(3 * M) / d ≤ ℓ x}, ∀ s : ℝ, |s - t| < δ →
      |D (s, x) - D (t, x)| < η) :
    ∀ x, poleGap σ d (τ 0) c F ℓ (τ N) (v N) x ≤
      E + η + 2 * η * (τ N - τ 0) := by
  let S (j : ℕ) := comparisonTime (τ 0) c (τ j)
  let g := fun j => poleGap σ d (τ 0) c F ℓ (τ j) (v j)
  have proper (j) (hj : j ≤ N) : S j ∈ Ioo 0 b :=
    ⟨hl.trans_le (range j hj).1, (range j hj).2.trans_lt ht⟩
  have init : S 0 = τ 0 := by simp [S, comparisonTime]
  have first (x : X) : g 0 x ≤ E + η := by
    have b₀ := bounded _ (proper 0 (Nat.zero_le N)) x
    rw [init] at b₀
    have p := mul_nonpos_of_nonneg_of_nonpos hd.le (neg x)
    have q := mul_le_mul_of_nonneg_left (abs_le.mp b₀).1 hd.le
    change σ * (v 0 x - c * F (S 0, x)) + d * ℓ x ≤ _
    rw [init]
    have sc := congrArg (· * F (τ 0, x)) scale
    rcases sign with rfl | rfl <;> linarith [abs_le.mp (start x)]
  have cont (j) (hj : j ≤ N) : Continuous (g j) := by
    have cf : Continuous (fun x => F (S j, x)) :=
      smooth.values.comp_continuous (continuous_const.prodMk continuous_id)
        (fun x => ⟨proper j hj, mem_univ x⟩)
    exact (continuous_const.mul ((grid.continuous j hj).sub
      (continuous_const.mul cf))).add (continuous_const.mul pole)
  have upper (j) (hj : j ≤ N) (x : X) : g j x ≤ 3 * M + d * ℓ x := by
    have hF := abs_le.mp (bounded _ (proper j hj) x)
    have hV := abs_le.mp (grid.bound j hj x)
    have hM := (abs_nonneg _).trans (grid.bound j hj x)
    have h₁ := mul_le_mul_of_nonneg_left hF.1 hc.le
    have h₂ := mul_le_mul_of_nonneg_left hF.2 hc.le
    have h₃ := mul_le_mul_of_nonneg_right cap hM
    change σ * (v j x - c * F (S j, x)) + d * ℓ x ≤ _
    rcases sign with rfl | rfl <;> linarith
  refine le_of_pole_increments (τ := τ) compact hd first (add_nonneg e0 he.le)
    (show 0 ≤ 2 * η by positivity) (fun j hj => (mesh j hj).1) cont upper ?_ N le_rfl
  intro j hj x hx high
  refine (grid.step j hj).increment sign hd hc scale (mesh j hj).1
    (proper _ hj) high ?_ ?_ rate
  · intro s hs
    exact smooth.deriv s ⟨(proper _ (Nat.le_of_succ_le hj)).1.trans_le hs.1,
      hs.2.trans_lt (proper _ hj).2⟩ x
  · intro s hs
    apply osc _ (range _ hj) x hx
    rw [abs_of_neg (sub_neg.mpr hs.2)]
    have eq : S (j + 1) - S j = (τ (j + 1) - τ j) / c := by
      unfold S comparisonTime
      ring
    have len : S (j + 1) - S j < δ := by
      rw [eq, div_lt_iff₀ hc, mul_comm]
      exact (mesh j hj).2
    change -(s - S (j + 1)) < δ
    linarith [show S j < s from hs.1]

end Complex
