import Continuation.DiracLocalGraph.GraphLimitExistence
import Continuation.DiracSupportedGraph.ActualLocalizedL2
import Continuation.SpinCCompatibility.NativeTestCompatibility
import Continuation.DiracH2Operator.NativeH1Square
import Continuation.DiracH2Faithfulness.ActualFaithfulness

/-! Local graph approximation predicates for the original chiral spaces and maps. -/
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
private local instance weakCutoffBorel : MeasurableSpace M := borel M
private local instance weakCutoffBorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))
attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete
  negativeEnergyH1Inner negativeEnergyL2Inner negativeEnergyTargetInner negativeEnergyH1Complete


local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "Aₛ" => spinCConnectionForms s.smoothFrameLiftCover
local notation "qₛ" => metricCoframe s.smoothFrameLiftCover
local notation "hmₛ" => spinCCocycle_matchesCoframes s.smoothFrameLiftCover
local notation "Rₛ" => spinCFrameRegularity s.smoothFrameLiftCover
local notation "D₊" => Spin4.WeakDirac4.positiveTestOperator Aₛ s.metric qₛ hmₛ Rₛ

local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "H₋" => HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "H₊" => HermitianSectionH2.H2 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
/-- An existential approximation statement on the original positive H2 graph. -/
abbrev positiveNativeH2LocalGraphApproximation (χ : C^∞⟮I, M; ℝ⟯) (u : H₊) : Prop :=
  DiracLocalGraph.HasLocalizedGraphApproximation
    (HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)
    (fun ψ => HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb
      (Spin4.WeakDirac4.positiveTestOperator Aₛ s.metric qₛ hmₛ Rₛ ψ))
    (HermitianSectionH2.inclusion I s.metric ρ a b ha hb)
    (positiveNativeL2Multiplier s χ (HermitianSectionH2.inclusion I s.metric ρ a b ha hb u))

/-- An existential approximation statement on the original negative H2 graph. -/
abbrev negativeNativeH2LocalGraphApproximation (χ : C^∞⟮I, M; ℝ⟯) (u : H₋) : Prop :=
  DiracLocalGraph.HasLocalizedGraphApproximation
    (HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)
    (fun ψ => HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb
      (Spin4.WeakDirac4.negativeTestOperator Aₛ s.metric qₛ hmₛ Rₛ ψ))
    (HermitianSectionH2.inclusion I s.metric ρ a b ha hb)
    (negativeNativeL2Multiplier s χ (HermitianSectionH2.inclusion I s.metric ρ a b ha hb u))

end Smoothability.SpinSpinCCompatibility
