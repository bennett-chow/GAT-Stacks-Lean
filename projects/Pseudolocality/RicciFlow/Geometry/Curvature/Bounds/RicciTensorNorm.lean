/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.Bounds.RicciOperatorNorm

/-! # Full intrinsic Ricci norm from the Riemann tensor norm -/
noncomputable section
open Bundle Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Curvature
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- A coarse dimension-only bound for the full intrinsic Ricci tensor norm.
This is stronger than a quadratic-form estimate and is suitable for tensor
Cauchy-Schwarz in scalar derivative estimates. No dimension restriction is needed. -/
theorem ricci_normSq_le_dimension_four_mul_rmNormSq
    (g : SmoothRiemannianMetric I M) (x : M) :
    normSq0S g x 2 (metricRicci g x) ≤
      (Module.finrank ℝ E : ℝ) ^ 4 * normSq0S g x 4 (metricRm04At g x) := by
  classical
  obtain ⟨e, he⟩ := exists_orthonormal_basis g x
  have hi := metricInverseInBasis_of_orthonormal g e he
  let B := (Module.finrank ℝ E : ℝ) * Real.sqrt (normSq0S g x 4 (metricRm04At g x))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hc (slots : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x))) :
      |component0S e (metricRicci g x) slots| ≤ B := by
    have hh := metricRicciComp_le g e he (slots 0) (slots 1)
    have hv : (fun i => e (slots i)) = vec2 (e (slots 0)) (e (slots 1)) := by
      funext i
      fin_cases i <;> rfl
    have hd : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
    simp only [Fintype.card_fin, hd] at hh
    simpa only [component0S_apply, hv, metricRicci_apply, B] using hh
  have hbound := normSq0S_le_card_of_component_bound g x 2 e hi (metricRicci g x) B hB hc
  have hcard : (Fintype.card (Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) =
      (Module.finrank ℝ E : ℝ) ^ 2 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rfl
  rw [hcard] at hbound
  dsimp only [B] at hbound
  rw [mul_pow, Real.sq_sqrt (normSq0S_nonneg g x 4 _)] at hbound
  convert hbound using 1
  ring

end RicciFlow.Geometry.Curvature
