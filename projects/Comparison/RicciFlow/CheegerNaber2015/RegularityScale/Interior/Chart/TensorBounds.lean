/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.CurvatureJet

/-! # Coordinate bounds for the invariant norm of a covariant tensor -/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem normSq0S_le_of_chart_component_bounds (g : SmoothRiemannianMetric I M) {x : M}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I x))
    {a : ι → ι → ℝ}
    (hi : MetricInverseInBasis g x b a) {s : ℕ} (T : Tensor0SSpace s I x)
    {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (ha : ∀ i j, |a i j| ≤ K)
    (hT : ∀ i : Fin s → ι, |T (fun k => b (i k))| ≤ C) :
    normSq0S g x s T ≤
      (Fintype.card ι : ℝ) ^ s * ((Fintype.card ι : ℝ) ^ s * (K ^ s * C ^ 2)) := by
  rw [normSq0S_eq_coord g x s b _ hi]
  change (∑ i : Fin s → ι, ∑ j : Fin s → ι,
    (∏ p : Fin s, a (i p) (j p)) * T (fun k => b (i k)) * T (fun k => b (j k))) ≤ _
  have hprod (i j : Fin s → ι) : |∏ p : Fin s, a (i p) (j p)| ≤ K ^ s := by
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun p _ => ha (i p) (j p))).trans_eq
      (by simp)
  calc
    _ ≤ ∑ _i : Fin s → ι, ∑ _j : Fin s → ι, K ^ s * C ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      apply (le_abs_self _).trans
      rw [abs_mul, abs_mul, sq, ← mul_assoc]
      exact mul_le_mul (mul_le_mul (hprod i j) (hT i) (abs_nonneg _) (pow_nonneg hK s))
        (hT j) (abs_nonneg _) (mul_nonneg (pow_nonneg hK s) hC)
    _ = _ := by simp

end DifferentialGeometry
