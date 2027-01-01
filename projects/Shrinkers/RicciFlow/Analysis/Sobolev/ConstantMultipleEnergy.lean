/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CompactEnergy
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-! # Actual gradient-energy scaling for locally Lipschitz scalar tests -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry Filter
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Sobolev
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
/-- Constant multiplication scales the actual gradient energy of a chartwise
locally Lipschitz test by the square of the constant. This applies slice by
slice to the temporal factor of a space-time cutoff, including a zero factor. -/
theorem integral_gradient_energy_const_mul_of_chart_locallyLipschitz
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (f ∘ (extChartAt I α).symm)) (c : ℝ) :
    (∫ x, g.inner x (gradientFun g (fun y => c * f y) x)
      (gradientFun g (fun y => c * f y) x) ∂riemannianVolumeMeasure I M g) =
      c ^ 2 * ∫ x, g.inner x (gradientFun g f x) (gradientFun g f x)
        ∂riemannianVolumeMeasure I M g := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Integration.Measure.ae_mdifferentiableAt_of_chart_locallyLipschitz g hf]
    with x hx
  have hs : (fun y => c * f y) = c • f := rfl
  rw [hs, gradientFun_const_smul g c hx]
  erw [map_smul, map_smul]
  simp only [smul_apply, smul_eq_mul]
  ring

end RicciFlow.Analysis.Sobolev
