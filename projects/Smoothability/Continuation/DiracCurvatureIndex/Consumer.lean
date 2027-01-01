import Continuation.DiracCurvatureIndex.All

/-! The index theorem requires only the original compact closed tangent Spin manifold. -/
noncomputable section
open MeasureTheory
open scoped Manifold ContDiff
namespace Smoothability.SpinSpinCCompatibility

variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [Nonempty M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

example (s : TangentSpinLift I M) :
    (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) =
      (1 / (192 * Real.pi ^ 2)) * ∫ p,
        let e := (s.frameProjection
          (⟨p, (1 : spinGroup (TauCeti.realCliffordForm 4 0))⟩ : s.TotalSpace)).frame
        s.tangentCurvatureTraceFourForm p (fun i => e (Pi.single i 1)) ∂s.metricVolume :=
  positiveSpinorH1Dirac_index_eq_curvature_integral (s := s)

end Smoothability.SpinSpinCCompatibility
