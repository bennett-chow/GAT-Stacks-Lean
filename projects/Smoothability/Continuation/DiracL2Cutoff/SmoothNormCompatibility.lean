import Continuation.DiracH1CutoffJets.ActualCutoffJets

/-! Exact L2 norm comparison for the actual smooth chiral inclusions. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology IndexTheory.Index.ComplexSmoothSections
namespace Smoothability.SpinSpinCCompatibility
attribute [local instance] energyResolventCompatibility_positive_norm
  energyResolventCompatibility_positive_inner energyResolventCompatibility_positive_real
  energyResolventCompatibility_negative_norm energyResolventCompatibility_negative_inner
  energyResolventCompatibility_negative_real
attribute [local instance] H1Compatibility_local_1 H1Compatibility_local_2
  H1Compatibility_local_3 H1Compatibility_local_4 H1Compatibility_local_5
  H1Compatibility_local_6 H1Compatibility_local_7 H1Compatibility_local_8
  H1Compatibility_local_9 H1Compatibility_local_10 H1Compatibility_local_11
  H1Compatibility_local_12 H1Compatibility_local_13 H1Compatibility_local_14
  H1Compatibility_local_15
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance cutoffNormBorel : MeasurableSpace M := borel M
private local instance cutoffNormBorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2

/-- The literal donor smooth L2 norm agrees with the full native smooth-spinor
L2 norm under the actual chiral inclusion. -/
theorem positiveSmoothL2_norm_native
    (ψ : ContMDiffSection I
      (Module.End.eigenspace (Matrix.toLin' PositiveCliffordQuaternionic.chirality) 1) ∞
      (s.chiralSpinorCore 1).Fiber) :
    ‖positiveSmoothL2Equiv s ψ‖ =
      ‖(show s.SmoothSpinorL2 from s.nativePositiveSpinorInclusion ψ)‖ := by
  calc
    _ = ‖Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
        (positiveSmoothL2Equiv s ψ)‖ :=
      ((Spin4.positiveSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover)
        s.metric).norm_map _).symm
    _ = ‖s.positiveSpinorL2Embedding ψ‖ := positiveL2Embedding_norm s ψ
    _ = _ := by
      change ‖(s.positiveSpinorL2Embedding ψ : s.SpinorL2)‖ = _
      rw [s.positiveSpinorL2Embedding_apply]
      exact s.spinorL2Embedding.norm_map _

/-- The literal donor smooth L2 norm agrees with the full native smooth-spinor
L2 norm under the actual chiral inclusion. -/
theorem negativeSmoothL2_norm_native
    (ψ : ContMDiffSection I
      (Module.End.eigenspace (Matrix.toLin' PositiveCliffordQuaternionic.chirality) (-1)) ∞
      (s.chiralSpinorCore (-1)).Fiber) :
    ‖negativeSmoothL2Equiv s ψ‖ =
      ‖(show s.SmoothSpinorL2 from s.nativeNegativeSpinorInclusion ψ)‖ := by
  calc
    _ = ‖Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover) s.metric
        (negativeSmoothL2Equiv s ψ)‖ :=
      ((Spin4.negativeSmoothEmbedding (spinCCocycle s.smoothFrameLiftCover)
        s.metric).norm_map _).symm
    _ = ‖s.negativeSpinorL2Embedding ψ‖ := negativeL2Embedding_norm s ψ
    _ = _ := by
      change ‖(s.negativeSpinorL2Embedding ψ : s.SpinorL2)‖ = _
      rw [s.negativeSpinorL2Embedding_apply]
      exact s.spinorL2Embedding.norm_map _

end Smoothability.SpinSpinCCompatibility
