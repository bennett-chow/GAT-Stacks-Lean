/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Matrix.EuclideanMatrixEntry
import RicciFlow.Geometry.Metric.VectorFiniteSumSquared
import RicciFlow.Geometry.Operator.Gradient.FiniteCombinations
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure

/-! # Actual slice energy of a matrix combination

The Euclidean operator norm controls each coefficient; intrinsic finite
Cauchy--Schwarz then transfers the actual integrated gradient energies.
This supplies the old-coordinate energy estimate in the rank-two
transformation argument without an assumed bound on the combined row.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] in
/-- The actual gradient energy of a row combination is bounded by the
individual slice budgets and the actual Euclidean operator norm.
All integrability is derived from smoothness and compactness. -/
theorem integral_normGradSq_matrix_combination_le
    (g : SmoothRiemannianMetric I M) (μ : Measure M) [IsFiniteMeasure μ]
    {k : ℕ} (y : Fin k → M → ℝ) (hy : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (y j))
    (A : Matrix (Fin k) (Fin k) ℝ) (i : Fin k) {C : ℝ}
    (henergy : ∀ j, (∫ x, normGradSqFun g (y j) x ∂μ) ≤ C) :
    (∫ x, normGradSqFun g (∑ j, A i j • y j) x ∂μ) ≤
      (k : ℝ) ^ 2 * ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A‖ ^ 2 * C := by
  classical
  let N := ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A‖
  have hc (j : Fin k) : (A i j) ^ 2 ≤ N ^ 2 := by
    have hh := RicciFlow.Analysis.Matrix.abs_entry_le_toEuclideanCLM_norm A i j
    have hs := pow_le_pow_left₀ (abs_nonneg (A i j)) hh 2
    simpa only [sq_abs, N] using hs
  have hsum : (∑ j, (A i j) ^ 2) ≤ (k : ℝ) * N ^ 2 := by
    calc
      _ ≤ ∑ _j : Fin k, N ^ 2 := Finset.sum_le_sum (fun j _ => hc j)
      _ = _ := by simp
  have hys (j : Fin k) (x : M) : MDifferentiableAt I 𝓘(ℝ) (y j) x :=
    (hy j).mdifferentiableAt (by simp)
  have hpoint (x : M) : normGradSqFun g (∑ j, A i j • y j) x ≤
      ((k : ℝ) * N ^ 2) * (∑ j, normGradSqFun g (y j) x) := by
    have hh := g.inner_sum_smul_self_le x Finset.univ (fun j => A i j)
      (fun j => gradientFun g (y j) x)
    change g.inner x (gradientFun g _ x) (gradientFun g _ x) ≤ _
    rw [gradientFun_sum_smul g Finset.univ (fun j => A i j) (fun j _ => hys j x)]
    apply hh.trans
    exact mul_le_mul_of_nonneg_right hsum
      (Finset.sum_nonneg (fun j _ => normGradSqFun_nonneg g (y j) x))
  have hi (j : Fin k) : Integrable (fun x => normGradSqFun g (y j) x) μ :=
    (normGradSqFun_continuous g (hy j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcombined : ContMDiff I 𝓘(ℝ) ∞ (∑ j, A i j • y j) :=
    contMDiff_finsetSum' (fun j _ =>
      show ContMDiff I 𝓘(ℝ) ∞ (fun x => A i j * y j x) from contMDiff_const.mul (hy j))
  have hiA : Integrable (fun x => normGradSqFun g (∑ j, A i j • y j) x) μ :=
    (normGradSqFun_continuous g hcombined).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiS : Integrable (fun x => ∑ j, normGradSqFun g (y j) x) μ :=
    integrable_finsetSum Finset.univ (fun j _ => hi j)
  have hbound := integral_mono hiA (hiS.const_mul ((k : ℝ) * N ^ 2)) hpoint
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun j _ => hi j)] at hbound
  have hE : (∑ j, ∫ x, normGradSqFun g (y j) x ∂μ) ≤ (k : ℝ) * C := by
    calc
      _ ≤ ∑ _j : Fin k, C := Finset.sum_le_sum (fun j _ => henergy j)
      _ = _ := by simp
  calc
    _ ≤ ((k : ℝ) * N ^ 2) * (∑ j, ∫ x, normGradSqFun g (y j) x ∂μ) := hbound
    _ ≤ ((k : ℝ) * N ^ 2) * ((k : ℝ) * C) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by dsimp only [N]; ring

end RicciFlow.Geometry.Operator
