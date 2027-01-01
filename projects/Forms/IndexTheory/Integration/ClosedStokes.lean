import IndexTheory.Integration.TopFormIntegral
import IndexTheory.Integration.VolumeContraction
import IndexTheory.Integration.VolumeDivergence
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.CompactSupport

/-! # Stokes on a compact boundaryless manifold -/

open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

noncomputable section

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every exact top form has integral zero on a compact boundaryless manifold. -/
theorem integralTopForm_exteriorDerivative_eq_zero {n : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (n + 1))
    (α : DifferentialForm I M n) :
    integralTopForm g o (DifferentialForm.exteriorDerivative α) = 0 := by
  let X := metricVolumeContractionInv g o α
  have hX := interiorProduct_metricVolumeContractionInv g o α
  have hd : integralTopForm g o (DifferentialForm.exteriorDerivative α) =
      ∫ x, divergenceG g X x ∂riemannianVolumeMeasure (I := I) (M := M) g := by
    apply integral_congr_ae
    filter_upwards with x
    apply topFormDensity_eq_of_eq_smul
    rw [← hX]
    exact exteriorDerivative_interiorProduct_metricVolumeForm_apply g o X x
  rw [hd]
  exact integral_divergence_eq_zero_of_compact g X

end IndexTheory
