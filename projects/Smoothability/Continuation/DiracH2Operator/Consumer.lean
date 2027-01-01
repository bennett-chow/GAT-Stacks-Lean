import Continuation.DiracH2Operator.All

/-! Standalone consumers of both actual H2 operators and their compatibility laws. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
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
  {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance nativeH2Borel : MeasurableSpace M := borel M
private local instance nativeH2BorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))
attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete
  negativeEnergyH1Inner negativeEnergyL2Inner negativeEnergyTargetInner negativeEnergyH1Complete


local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "Aₛ" => spinCConnectionForms s.smoothFrameLiftCover
local notation "qₛ" => metricCoframe s.smoothFrameLiftCover
local notation "hmₛ" => spinCCocycle_matchesCoframes s.smoothFrameLiftCover
local notation "Rₛ" => spinCFrameRegularity s.smoothFrameLiftCover
local notation "D₊" => Spin4.WeakDirac4.positiveTestOperator Aₛ s.metric qₛ hmₛ Rₛ
local notation "D₋" => Spin4.WeakDirac4.negativeTestOperator Aₛ s.metric qₛ hmₛ Rₛ



example (ψ : Spin4.PositiveSmoothL2 Cₛ s.metric) :
    positiveNativeH2Dirac s ρ a b ha hb
      (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ) =
        smoothEmbeddingH1 I s.metric ρ a b ha hb (D₊ ψ) :=
  positiveNativeH2Dirac_smooth s ρ a b ha hb ψ

example :
    (inclusion I s.metric ρ a b ha hb).comp (positiveNativeH2Dirac s ρ a b ha hb) =
      (positiveNativeH1Dirac s ρ a b ha hb).comp
        (HermitianSectionH2.toH1 I s.metric ρ a b ha hb) :=
  positiveNativeH2Dirac_nativeH1_square s ρ a b ha hb

example (D₂ : HermitianSectionH2.H2 (F := Spin4.positiveSpinors)
      (V := V₊) I s.metric ρ a b ha hb →L[ℂ]
      H1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb)
    (hD : ∀ ψ : Spin4.PositiveSmoothL2 Cₛ s.metric,
      D₂ (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ) =
        smoothEmbeddingH1 I s.metric ρ a b ha hb (D₊ ψ)) :
    D₂ = positiveNativeH2Dirac s ρ a b ha hb :=
  positiveNativeH2Dirac_unique s ρ a b ha hb D₂ hD

example (ψ : Spin4.NegativeSmoothL2 Cₛ s.metric) :
    negativeNativeH2Dirac s ρ a b ha hb
      (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ) =
        smoothEmbeddingH1 I s.metric ρ a b ha hb (D₋ ψ) :=
  negativeNativeH2Dirac_smooth s ρ a b ha hb ψ

example :
    (inclusion I s.metric ρ a b ha hb).comp (negativeNativeH2Dirac s ρ a b ha hb) =
      (negativeNativeH1Dirac s ρ a b ha hb).comp
        (HermitianSectionH2.toH1 I s.metric ρ a b ha hb) :=
  negativeNativeH2Dirac_nativeH1_square s ρ a b ha hb

example (D₂ : HermitianSectionH2.H2 (F := Spin4.negativeSpinors)
      (V := V₋) I s.metric ρ a b ha hb →L[ℂ]
      H1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb)
    (hD : ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      D₂ (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ) =
        smoothEmbeddingH1 I s.metric ρ a b ha hb (D₋ ψ)) :
    D₂ = negativeNativeH2Dirac s ρ a b ha hb :=
  negativeNativeH2Dirac_unique s ρ a b ha hb D₂ hD

end Smoothability.SpinSpinCCompatibility
