/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.DerivativeENorm

/-! # Sums of reference-covariant metric derivative suprema

The sum over derivative orders matches the geometric-closeness convention.
Extended nonnegative values permit open and unbounded comparison domains.
The existing `metricDerivENormSupOn` instead takes a supremum over orders.
-/

noncomputable section
open Set DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Metric
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The sum, through order `p`, of the suprema of the reference-covariant
metric-difference norms on `K`. No compactness or boundedness is assumed. -/
def metricDerivENormSumOn (K : Set M) (p : ℕ)
    (g h gRef : SmoothRiemannianMetric I M) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (p + 1), ⨆ (x : M) (_ : x ∈ K),
    ENNReal.ofReal (metricDerivNorm j g h gRef x)

/-- A fixed derivative at a fixed point is bounded by the sum norm. -/
theorem ofReal_metricDerivNorm_le_sum (K : Set M) (p : ℕ)
    (g h gRef : SmoothRiemannianMetric I M) {j : ℕ} (hj : j ≤ p)
    {x : M} (hx : x ∈ K) :
    ENNReal.ofReal (metricDerivNorm j g h gRef x) ≤ metricDerivENormSumOn K p g h gRef := by
  unfold metricDerivENormSumOn
  calc
    _ ≤ ⨆ (y : M) (_ : y ∈ K), ENNReal.ofReal (metricDerivNorm j g h gRef y) :=
      le_iSup_of_le x (le_iSup_of_le hx le_rfl)
    _ ≤ _ := Finset.single_le_sum
      (f := fun q => ⨆ (y : M) (_ : y ∈ K), ENNReal.ofReal (metricDerivNorm q g h gRef y))
      (fun _ _ => bot_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- The supremum over orders is at most the sum over orders. -/
theorem metricDerivENormSupOn_le_sum (K : Set M) (p : ℕ)
    (g h gRef : SmoothRiemannianMetric I M) :
    metricDerivENormSupOn K p g h gRef ≤ metricDerivENormSumOn K p g h gRef := by
  exact (metricDerivENormSupOn_le_iff _ _ _ _ _ _).mpr
    (fun _ hj _ hx => ofReal_metricDerivNorm_le_sum K p g h gRef hj hx)

/-- The converse comparison has the exact number-of-orders factor. -/
theorem metricDerivENormSumOn_le_mul_sup (K : Set M) (p : ℕ)
    (g h gRef : SmoothRiemannianMetric I M) :
    metricDerivENormSumOn K p g h gRef ≤
      (p + 1 : ℝ≥0∞) * metricDerivENormSupOn K p g h gRef := by
  calc
    _ ≤ ∑ _j ∈ Finset.range (p + 1), metricDerivENormSupOn K p g h gRef := by
      apply Finset.sum_le_sum
      intro j hj
      exact iSup_le fun x => iSup_le fun hx =>
        ofReal_metricDerivNorm_le_sup K p g h gRef (by simpa using hj) hx
    _ = _ := by simp [nsmul_eq_mul]

/-- Restricting the domain and the derivative order decreases the sum norm. -/
theorem metricDerivENormSumOn_mono {K L : Set M} (hKL : K ⊆ L)
    {p q : ℕ} (hpq : p ≤ q) (g h gRef : SmoothRiemannianMetric I M) :
    metricDerivENormSumOn K p g h gRef ≤ metricDerivENormSumOn L q g h gRef := by
  calc
    _ ≤ ∑ j ∈ Finset.range (p + 1), ⨆ (x : M) (_ : x ∈ L),
        ENNReal.ofReal (metricDerivNorm j g h gRef x) := by
      apply Finset.sum_le_sum
      intro j _
      exact iSup_le fun x => iSup_le fun hx => le_iSup_of_le x
        (le_iSup_of_le (hKL hx) le_rfl)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => bot_le)

/-- Empty comparison domains have zero sum norm. -/
@[simp] theorem metricDerivENormSumOn_empty (p : ℕ)
    (g h gRef : SmoothRiemannianMetric I M) :
    metricDerivENormSumOn ∅ p g h gRef = 0 := by simp [metricDerivENormSumOn]

/-- Identical metrics have zero sum norm for any reference connection. -/
@[simp] theorem metricDerivENormSumOn_self (K : Set M) (p : ℕ)
    (g gRef : SmoothRiemannianMetric I M) :
    metricDerivENormSumOn K p g g gRef = 0 := by
  simp only [metricDerivENormSumOn, metricDerivNorm_self, ENNReal.ofReal_zero,
    ENNReal.iSup_zero, Finset.sum_const_zero]

/-- A pointwise bound on the finite sum bounds the supremum over all orders. -/
theorem metricDerivENormSupOn_le_of_pointwise_sum_le (K : Set M) (p : ℕ)
    (g h gRef : SmoothRiemannianMetric I M) (C : ℝ)
    (hC : ∀ x ∈ K, (∑ j ∈ Finset.range (p + 1), metricDerivNorm j g h gRef x) ≤ C) :
    metricDerivENormSupOn K p g h gRef ≤ ENNReal.ofReal C := by
  apply (metricDerivENormSupOn_le_iff _ _ _ _ _ _).mpr
  intro j hj x hx
  apply ENNReal.ofReal_le_ofReal
  have hn (q : ℕ) : 0 ≤ metricDerivNorm q g h gRef x := Real.sqrt_nonneg _
  have hs : metricDerivNorm j g h gRef x ≤
      ∑ q ∈ Finset.range (p + 1), metricDerivNorm q g h gRef x :=
    Finset.single_le_sum (fun q _ => hn q) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact hs.trans (hC x hx)

/-- The finite pointwise sum is bounded by the sum of the separate suprema. -/
theorem ofReal_sum_metricDerivNorm_le_sum (K : Set M) (p : ℕ)
    (g h gRef : SmoothRiemannianMetric I M) {x : M} (hx : x ∈ K) :
    ENNReal.ofReal (∑ j ∈ Finset.range (p + 1), metricDerivNorm j g h gRef x) ≤
      metricDerivENormSumOn K p g h gRef := by
  have hn (j : ℕ) : 0 ≤ metricDerivNorm j g h gRef x := Real.sqrt_nonneg _
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hn j)]
  exact Finset.sum_le_sum fun _ _ => le_iSup_of_le x (le_iSup_of_le hx le_rfl)

end DifferentialGeometry.Geometry.Metric
