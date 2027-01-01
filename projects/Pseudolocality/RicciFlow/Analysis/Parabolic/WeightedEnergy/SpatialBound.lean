/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.SpatialSquare

/-! # Sharp spatial weighted heat bound from the actual weight gradient -/
noncomputable section
open Bundle Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The sharp spatial inequality follows from the completed square and an
actual pointwise gradient bound for the weight. -/
theorem weighted_spatial_heat_le (g : SmoothRiemannianMetric I M)
    (w u : M → ℝ) (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {k : ℝ}
    (hgrad : ∀ x, g.inner x (gradientFun g w x) (gradientFun g w x) ≤ k * w x ^ 2) :
    (∫ x, w x ^ 2 * u x * laplacian (LeviCivita g) g u x
      ∂riemannianVolumeMeasure I M g) ≤
      k * ∫ x, w x ^ 2 * u x ^ 2 ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let ws : SmoothScalar g := ⟨w, hw⟩
  have hi : Integrable (fun x => u x ^ 2 *
      g.inner x (gradientFun g w x) (gradientFun g w x)) μ :=
    (hu.continuous.pow 2 |>.mul (ws.continuous_inner_grad ws)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hm : Integrable (fun x => w x ^ 2 * u x ^ 2) μ :=
    ((hw.continuous.pow 2).mul (hu.continuous.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [weighted_spatial_square g w u hw hu]
  have hn : 0 ≤ ∫ x, g.inner x (gradientFun g (fun y => w y * u y) x)
      (gradientFun g (fun y => w y * u y) x) ∂μ :=
    integral_nonneg (fun x => metric_inner_self_nonneg g x _)
  have hb : (∫ x, u x ^ 2 * g.inner x (gradientFun g w x) (gradientFun g w x) ∂μ) ≤
      k * ∫ x, w x ^ 2 * u x ^ 2 ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono hi (hm.const_mul k)
    intro x
    calc
      _ ≤ u x ^ 2 * (k * w x ^ 2) :=
        mul_le_mul_of_nonneg_left (hgrad x) (sq_nonneg _)
      _ = _ := by ring
  dsimp only [μ] at hn hb
  linarith only [hn, hb]

end RicciFlow.Analysis.Parabolic
