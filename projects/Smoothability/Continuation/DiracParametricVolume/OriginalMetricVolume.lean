import Continuation.DiracParametricVolume.GlobalVolume
import Smoothability.Topology.TangentSpinorIntegral

/-! Parametric transport for the literal original tangent-spin metric volume. -/
noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace Smoothability.SpinSpinCCompatibility
open DifferentialGeometry.Integral.Measure
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  (s : TangentSpinLift I M)

/-- The same raw density transports to the original volume, under its original Borel structure. -/
theorem map_paramDensity_eq_metricVolume (Ψ : OpenPartialHomeomorph E M)
    (he : ContMDiffOn 𝓘(ℝ, E) I 1 Ψ Ψ.source) :
    let _ : FiniteDimensional ℝ E := .of_finrank_pos (by rw [s.modelRank]; decide)
    @Measure.map E M (borel E) ‹MeasurableSpace M› Ψ
      (((modelHaar (E := E)).restrict Ψ.source).withDensity
        (fun w => ENNReal.ofReal (paramDensity s.metric Ψ w))) =
      s.metricVolume.restrict Ψ.target := by
  let _ : FiniteDimensional ℝ E := .of_finrank_pos (by rw [s.modelRank]; decide)
  borelize M
  exact map_paramDensity_eq_riemannianVolume s.metric Ψ he

end Smoothability.SpinSpinCCompatibility
