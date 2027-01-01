/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DensityFunctionals

/-! # A scalar lower bound for density Perelman energy
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
namespace DifferentialGeometry.PDE.RicciFlow.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- A scalar lower bound bounds the energy of any positive smooth probability
density from below; the gradient term contributes nonnegative energy. -/
theorem le_densityPerelmanEnergy_of_scalar_lower
    (g : SmoothRiemannianMetric I M) {τ c : ℝ} (hτ : 0 < τ)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ y, 0 < u y)
    (hmass : (∫ y, u y ∂riemannianVolumeMeasure I M g) = 1)
    (hscalar : ∀ y, c ≤ metricScalarAt g y) :
    c ≤ densityPerelmanEnergy g τ u := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hiu : Integrable u μ :=
    hu.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace u)
  have hf := perelmanPotential_contMDiff (Module.finrank ℝ E) hτ hu hpos
  have hcont := hu.continuous.mul
    ((normGradSqFun_continuous g hf).add (metricScalar_smooth g).continuous)
  have hie := hcont.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hm := integral_mono (hiu.mul_const c) hie (fun y =>
    mul_le_mul_of_nonneg_left ((hscalar y).trans
      (le_add_of_nonneg_left (normGradSqFun_nonneg g _ y))) (hpos y).le)
  rw [integral_mul_const,hmass,one_mul] at hm
  exact hm
end DifferentialGeometry.PDE.RicciFlow.Entropy
