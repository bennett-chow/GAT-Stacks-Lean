/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedChartGradientExcessIntegral
import RicciFlow.VolumeDichotomy.ClosedFiniteChartExcessMass

/-! # Recovering a partition on the physical gradient-excess support -/

noncomputable section
open Set Function Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators Topology
namespace RicciFlow.VolumeDichotomy

/-- The gradient excess of a finite sum is supported on the union of the
individual transported compact supports, including their boundaries. -/
theorem closedChart_gradient_excess_support_of_finite_sum
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
    {J : Type*} [Fintype J] {X : J → Type*} [∀ j, TopologicalSpace (X j)]
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) N) (a : ∀ j, X j → N)
    (ca : ∀ j, Continuous (a j)) (ia : ∀ j, Injective (a j))
    (f : ∀ j, X j → ℝ) (cf : ∀ j, HasCompactSupport (f j)) (L : ℝ) (hL : 0 ≤ L) :
    let F (y : N) := ∑ j, (a j).extend (f j) 0 y
    support (fun y => max (Real.sqrt (normGradSqFun G F y) - L) 0) ⊆
      ⋃ j, a j '' tsupport (f j) := by
  classical
  intro F
  let S := ⋃ j, a j '' tsupport (f j)
  have closed : IsClosed S := isClosed_iUnion_of_finite fun j => ((cf j).image (ca j)).isClosed
  have incl : tsupport F ⊆ S := by
    apply closure_minimal _ closed
    intro y hy
    by_contra outside
    apply hy
    apply Finset.sum_eq_zero
    intro j _
    have absent : y ∉ tsupport ((a j).extend (f j) 0) := by
      rw [(cf j).tsupport_extend_zero (ca j) (ia j)]
      exact fun inside => outside (mem_iUnion.mpr ⟨j,inside⟩)
    exact image_eq_zero_of_notMem_tsupport absent
  intro y nonzero
  by_contra out
  have off : y ∉ tsupport F := fun hy => out (incl hy)
  apply nonzero
  change max (Real.sqrt (G.inner y (gradientFun G F y) (gradientFun G F y)) - L) 0 = 0
  rw [RicciFlow.Geometry.Operator.gradientFun_eq_zero_of_notMem_tsupport G off,map_zero]
  simp [neg_nonpos.mpr hL]

/-- Uniform convergence of each of finitely many transported weights on
each seed core gives an approximate partition on the whole moving support. -/
theorem closedChart_partition_on_moving_support
    {J K N : Type*} [Fintype J] [Finite K] {X : K → Type*}
    (C : ∀ k, Set (X k)) (b : ∀ k, ℕ → X k → N) (w : J → ℕ → N → ℝ)
    (v : ∀ k, J → X k → ℝ) (S : ℕ → Set N)
    (inside : ∀ i, S i ⊆ ⋃ k, b k i '' C k)
    (partition : ∀ k x, x ∈ C k → ∑ j, v k j x = 1)
    (close : ∀ k j (δ : ℝ), 0 < δ → ∀ᶠ i in atTop, ∀ x ∈ C k,
      |w j i (b k i x) - v k j x| < δ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ y ∈ S i, |(∑ j, w j i y) - 1| ≤ ε := by
  classical
  intro ε pos
  let m : ℝ := Fintype.card J
  have hm : 0 ≤ m := Nat.cast_nonneg _
  let δ := ε / (m + 1)
  have hδ : 0 < δ := div_pos pos (by linarith)
  have cb : ∀ᶠ i in atTop, ∀ k j, ∀ x ∈ C k, |w j i (b k i x) - v k j x| < δ :=
    eventually_all.mpr fun k => eventually_all.mpr fun j => close k j δ hδ
  filter_upwards [cb] with i hi
  intro y hy
  obtain ⟨k,x,hx,rfl⟩ := mem_iUnion.mp (inside i hy)
  rw [← partition k x hx,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, |w j i (b k i x) - v k j x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : J, δ := Finset.sum_le_sum fun j _ => (hi k j x hx).le
    _ = m * δ := by simp [m]
    _ ≤ ε := by
      have h := (div_mul_cancel₀ ε (show m + 1 ≠ 0 by linarith))
      change m * (ε / (m + 1)) ≤ ε
      nlinarith [h, hδ.le]

end RicciFlow.VolumeDichotomy
