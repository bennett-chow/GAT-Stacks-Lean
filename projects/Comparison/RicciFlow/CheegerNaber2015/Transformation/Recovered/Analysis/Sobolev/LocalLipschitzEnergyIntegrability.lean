/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.IntrinsicLocalLipschitzExtension
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.GradientEnergyMeasurability

/-! Actual gradient energy is integrable from original local Lipschitz data. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local intrinsic Lipschitz control on an open set gives integrability of the
actual gradient energy on every measurable finite-volume subset. The original
function may be arbitrary outside the open set. -/
theorem integrableOn_normGradSq_of_local_intrinsic_lipschitz
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U S : Set M} {L : ℝ≥0}
    (hU : IsOpen U) (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hf : ∀ x ∈ U, ∀ y ∈ U,
      edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hfin : riemannianVolumeMeasure I M g S ≠ ⊤) :
    IntegrableOn (normGradSqFun g f) S (riemannianVolumeMeasure I M g) := by
  obtain ⟨F, hF, _, hgrad⟩ := exists_intrinsic_lipschitz_extension_eq_grad_on g hU hf
  apply (integrableOn_normGradSq_lipschitz_of_measure_ne_top g hF hfin).congr
  filter_upwards [ae_restrict_mem hS] with x hx
  simp only [normGradSqFun_def, hgrad x (hSU hx)]

end DifferentialGeometry
