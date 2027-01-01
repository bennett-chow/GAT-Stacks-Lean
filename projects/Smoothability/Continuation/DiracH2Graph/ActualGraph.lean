import Continuation.DiracH2Graph.CompletedLowerBound
import Continuation.DiracH2Graph.ClosedProduct

/-! Actual native H2 graph maps into the two original H1 spaces are closed embeddings.
This concerns the completed strong graph and makes no maximal weak-domain claim. -/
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

/-- The actual H2 input and native Dirac image, both valued in original H1 spaces. -/
def positiveNativeH2Graph : HermitianSectionH2.H2 (F := Spin4.positiveSpinors)
      (V := V₊) I s.metric ρ a b ha hb →L[ℂ]
    (H1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb ×
      H1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb) :=
  (HermitianSectionH2.toH1 I s.metric ρ a b ha hb).prod
    (positiveNativeH2Dirac s ρ a b ha hb)

/-- The completed elliptic bound makes the native H2 graph a closed embedding. -/
theorem positiveNativeH2Graph_isClosedEmbedding :
    Topology.IsClosedEmbedding (positiveNativeH2Graph s ρ a b ha hb) := by
  exact Smoothability.DiracH2Graph.isClosedEmbedding_prod_of_exists_norm_le
    (𝕜 := ℂ)
    (X := HermitianSectionH2.H2 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)
    (Y := H1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb)
    (Z := H1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb)
    (HermitianSectionH2.toH1 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)
    (positiveNativeH2Dirac s ρ a b ha hb)
    (exists_norm_positiveH2_le_toH1_add_nativeDirac s ρ a b ha hb)

/-- The actual native H2 graph has closed range in the product of original H1 spaces. -/
theorem positiveNativeH2Graph_isClosed_range :
    IsClosed (Set.range (positiveNativeH2Graph s ρ a b ha hb)) :=
  (positiveNativeH2Graph_isClosedEmbedding s ρ a b ha hb).isClosed_range

/-- The actual H2 input and native Dirac image, both valued in original H1 spaces. -/
def negativeNativeH2Graph : HermitianSectionH2.H2 (F := Spin4.negativeSpinors)
      (V := V₋) I s.metric ρ a b ha hb →L[ℂ]
    (H1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb ×
      H1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb) :=
  (HermitianSectionH2.toH1 I s.metric ρ a b ha hb).prod
    (negativeNativeH2Dirac s ρ a b ha hb)

/-- The completed elliptic bound makes the native H2 graph a closed embedding. -/
theorem negativeNativeH2Graph_isClosedEmbedding :
    Topology.IsClosedEmbedding (negativeNativeH2Graph s ρ a b ha hb) := by
  exact Smoothability.DiracH2Graph.isClosedEmbedding_prod_of_exists_norm_le
    (𝕜 := ℂ)
    (X := HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)
    (Y := H1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb)
    (Z := H1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb)
    (HermitianSectionH2.toH1 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)
    (negativeNativeH2Dirac s ρ a b ha hb)
    (exists_norm_negativeH2_le_toH1_add_nativeDirac s ρ a b ha hb)

/-- The actual native H2 graph has closed range in the product of original H1 spaces. -/
theorem negativeNativeH2Graph_isClosed_range :
    IsClosed (Set.range (negativeNativeH2Graph s ρ a b ha hb)) :=
  (negativeNativeH2Graph_isClosedEmbedding s ρ a b ha hb).isClosed_range

end Smoothability.SpinSpinCCompatibility
