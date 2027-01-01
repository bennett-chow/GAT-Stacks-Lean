import Smoothability
import Continuation.SpinCCompatibility.GenericProducerConsumer
import Continuation.SpinCCompatibility.All
import Continuation.SpinCCompatibility.ModelConsumer
import Continuation.SpinCCompatibility.NativeConsumer

/-! Independent coexistence consumer of the accepted root and the additive compatibility API. -/

noncomputable section
open Bundle Set IndexTheory.Index
open Smoothability Smoothability.SpinSpinCCompatibility
open scoped Manifold ContDiff

variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
  (s : TangentSpinLift I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))

private local instance consumerBorel : MeasurableSpace M := borel M
private local instance consumerBorelSpace : BorelSpace M := ⟨rfl⟩

-- The numerical theorem uses the underlying complex-linear index.
example : (positiveNativeH1Dirac s ρ a b ha hb).toLinearMap.index =
    s.positiveSpinorH1Dirac.toLinearMap.index :=
  index_positiveNativeH1Dirac s ρ a b ha hb

example : (negativeNativeH1Dirac s ρ a b ha hb).toLinearMap.index =
    s.negativeSpinorH1Dirac.toLinearMap.index :=
  index_negativeNativeH1Dirac s ρ a b ha hb

example : Even (positiveNativeH1Dirac s ρ a b ha hb).toLinearMap.index :=
  even_index_positiveNativeH1Dirac s ρ a b ha hb

example : Even (negativeNativeH1Dirac s ρ a b ha hb).toLinearMap.index :=
  even_index_negativeNativeH1Dirac s ρ a b ha hb

-- The independently bundled generic donor linear operator has the same literal value.
example (ψ : Spin4.PositiveSmoothL2 (spinCCocycle s.smoothFrameLiftCover) s.metric) (x : M) :
    HermitianSectionL2.toSection I _ (positiveNativeSmoothDirac s ψ) x =
      Spin4.bundleDiracPlusLinear (spinCConnectionForms s.smoothFrameLiftCover)
        s.metric (metricCoframe s.smoothFrameLiftCover)
        (HermitianSectionL2.toSection I _ ψ) x := rfl

-- The independently bundled generic donor linear operator has the same literal value.
example (ψ : Spin4.NegativeSmoothL2 (spinCCocycle s.smoothFrameLiftCover) s.metric) (x : M) :
    HermitianSectionL2.toSection I _ (negativeNativeSmoothDirac s ψ) x =
      Spin4.bundleDiracMinusLinear (spinCConnectionForms s.smoothFrameLiftCover)
        s.metric (metricCoframe s.smoothFrameLiftCover)
        (HermitianSectionL2.toSection I _ ψ) x := rfl

-- The numerical consumer's original named operator and underlying complex index.
example : (Spin4.H1Dirac4.positiveH1Dirac (spinCCocycle s.smoothFrameLiftCover)
      (spinCConnectionForms s.smoothFrameLiftCover) s.metric
      (metricCoframe s.smoothFrameLiftCover)
      (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
      (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb).toLinearMap.index =
    s.positiveSpinorH1Dirac.toLinearMap.index :=
  index_upstream_positiveH1Dirac s ρ a b ha hb

example : Even (Spin4.H1Dirac4.positiveH1Dirac (spinCCocycle s.smoothFrameLiftCover)
      (spinCConnectionForms s.smoothFrameLiftCover) s.metric
      (metricCoframe s.smoothFrameLiftCover)
      (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
      (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb).toLinearMap.index :=
  even_index_upstream_positiveH1Dirac s ρ a b ha hb

-- The numerical consumer's original named operator and underlying complex index.
example : (Spin4.H1Dirac4.negativeH1Dirac (spinCCocycle s.smoothFrameLiftCover)
      (spinCConnectionForms s.smoothFrameLiftCover) s.metric
      (metricCoframe s.smoothFrameLiftCover)
      (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
      (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb).toLinearMap.index =
    s.negativeSpinorH1Dirac.toLinearMap.index :=
  index_upstream_negativeH1Dirac s ρ a b ha hb

example : Even (Spin4.H1Dirac4.negativeH1Dirac (spinCCocycle s.smoothFrameLiftCover)
      (spinCConnectionForms s.smoothFrameLiftCover) s.metric
      (metricCoframe s.smoothFrameLiftCover)
      (spinCCocycle_matchesCoframes s.smoothFrameLiftCover)
      (spinCFrameRegularity s.smoothFrameLiftCover) ρ a b ha hb).toLinearMap.index :=
  even_index_upstream_negativeH1Dirac s ρ a b ha hb

-- A homotopy in the original actual determinant total space, with its literal zero section.
example : Nonempty
    ((Spin4.DeterminantIntegralClass4.zeroSection (spinCCocycle s.smoothFrameLiftCover)).Homotopy
      (determinantUnitSection s.smoothFrameLiftCover)) :=
  ⟨determinantZeroUnitHomotopy s.smoothFrameLiftCover⟩

open DifferentialGeometry.Topology in
example (τ : integralRelativeCohomology 2
    (Spin4.DeterminantIntegralClass4.puncturedDeterminant
      (spinCCocycle s.smoothFrameLiftCover))) :
    integralSingularCohomologyMap 2
      (Spin4.DeterminantIntegralClass4.zeroSection (spinCCocycle s.smoothFrameLiftCover))
      (integralRelativeToAbsoluteCohomology 2
        (Spin4.DeterminantIntegralClass4.puncturedDeterminant
          (spinCCocycle s.smoothFrameLiftCover)) τ) = 0 :=
  determinant_zeroSection_relative_pullback_zero s.smoothFrameLiftCover 2 τ
