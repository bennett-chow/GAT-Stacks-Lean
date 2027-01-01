import Continuation.DiracH2Graph.All

/-! Actual completed chiral graph consumers. -/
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
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance h2GraphBorel : MeasurableSpace M := borel M
private local instance h2GraphBorelSpace : BorelSpace M := ⟨rfl⟩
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

private local instance positiveNativeH2Complete :
    CompleteSpace (HermitianSectionH2.H2 (F := Spin4.positiveSpinors)
      (V := V₊) I s.metric ρ a b ha hb) :=
  HermitianSectionH2.h2Complete (F := Spin4.positiveSpinors)
    (V := V₊) I s.metric ρ a b ha hb

private local instance negativeNativeH2Complete :
    CompleteSpace (HermitianSectionH2.H2 (F := Spin4.negativeSpinors)
      (V := V₋) I s.metric ρ a b ha hb) :=
  HermitianSectionH2.h2Complete (F := Spin4.negativeSpinors)
    (V := V₋) I s.metric ρ a b ha hb

example : Topology.IsClosedEmbedding (positiveNativeH2Graph s ρ a b ha hb) :=
  positiveNativeH2Graph_isClosedEmbedding s ρ a b ha hb

example : IsClosed (Set.range (positiveNativeH2Graph s ρ a b ha hb)) :=
  positiveNativeH2Graph_isClosed_range s ρ a b ha hb

example : ∃ C : ℝ, 0 ≤ C ∧
    ∀ u : HermitianSectionH2.H2 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb,
      ‖u‖ ≤ C * (‖HermitianSectionH2.toH1 I s.metric ρ a b ha hb u‖ +
        ‖positiveNativeH2Dirac s ρ a b ha hb u‖) :=
  exists_norm_positiveH2_le_toH1_add_nativeDirac s ρ a b ha hb

example : Topology.IsClosedEmbedding (negativeNativeH2Graph s ρ a b ha hb) :=
  negativeNativeH2Graph_isClosedEmbedding s ρ a b ha hb

example : IsClosed (Set.range (negativeNativeH2Graph s ρ a b ha hb)) :=
  negativeNativeH2Graph_isClosed_range s ρ a b ha hb

example : ∃ C : ℝ, 0 ≤ C ∧
    ∀ u : HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb,
      ‖u‖ ≤ C * (‖HermitianSectionH2.toH1 I s.metric ρ a b ha hb u‖ +
        ‖negativeNativeH2Dirac s ρ a b ha hb u‖) :=
  exists_norm_negativeH2_le_toH1_add_nativeDirac s ρ a b ha hb

end Smoothability.SpinSpinCCompatibility
