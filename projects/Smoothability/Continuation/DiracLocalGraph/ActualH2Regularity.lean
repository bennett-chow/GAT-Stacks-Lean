import Continuation.DiracLocalGraph.ActualH2Realization
import Continuation.DiracLocalGraph.PositiveGlobalAssembly
import Continuation.DiracLocalGraph.NegativeGlobalAssembly
import Continuation.SpinCCompatibility.NativeNamedChoiceCompatibility

/-! H2 regularity for actual original H1 Dirac pairs, with no graph approximation premise. -/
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
private local instance realizationBorel : MeasurableSpace M := borel M
private local instance realizationBorelSpace : BorelSpace M := ⟨rfl⟩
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



/-- An actual original H1 Dirac pair has a unique original H2 realization. -/
theorem existsUnique_positiveNativeH2_of_H1_Dirac
    (u : H1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb)
    (f : H1 (F := Spin4.negativeSpinors)
      (V := V₋) I s.metric ρ a b ha hb)
    (hD : positiveNativeH1Dirac s ρ a b ha hb u = inclusion I s.metric ρ a b ha hb f) :
    ∃! z : HermitianSectionH2.H2 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb,
      HermitianSectionH2.toH1 I s.metric ρ a b ha hb z = u ∧
        positiveNativeH2Dirac s ρ a b ha hb z = f :=
  existsUnique_positiveNativeH2_of_smooth_graph_sequence s ρ a b ha hb u f
    (exists_positiveNativeH1Graph_approximation s ρ a b ha hb u f hD)

/-- Exact graph-domain equality between the actual H2 realization and H1 pairs
whose actual first Dirac image is represented in H1. -/
theorem positiveNativeH2_graph_domain_iff
    (u : H1 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb)
    (f : H1 (F := Spin4.negativeSpinors)
      (V := V₋) I s.metric ρ a b ha hb) :
    (∃ z : HermitianSectionH2.H2 (F := Spin4.positiveSpinors) (V := V₊)
        I s.metric ρ a b ha hb,
      HermitianSectionH2.toH1 I s.metric ρ a b ha hb z = u ∧
        positiveNativeH2Dirac s ρ a b ha hb z = f) ↔
      positiveNativeH1Dirac s ρ a b ha hb u = inclusion I s.metric ρ a b ha hb f := by
  constructor
  · rintro ⟨z, rfl, rfl⟩
    exact (DFunLike.congr_fun (positiveNativeH1Dirac_eq_upstream s ρ a b ha hb)
      (HermitianSectionH2.toH1 I s.metric ρ a b ha hb z)).trans
      (positiveNativeH2Dirac_inclusion s ρ a b ha hb z).symm
  · intro hD
    exact (existsUnique_positiveNativeH2_of_H1_Dirac s ρ a b ha hb u f hD).exists

/-- An actual original H1 Dirac pair has a unique original H2 realization. -/
theorem existsUnique_negativeNativeH2_of_H1_Dirac
    (u : H1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb)
    (f : H1 (F := Spin4.positiveSpinors)
      (V := V₊) I s.metric ρ a b ha hb)
    (hD : negativeNativeH1Dirac s ρ a b ha hb u = inclusion I s.metric ρ a b ha hb f) :
    ∃! z : HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb,
      HermitianSectionH2.toH1 I s.metric ρ a b ha hb z = u ∧
        negativeNativeH2Dirac s ρ a b ha hb z = f :=
  existsUnique_negativeNativeH2_of_smooth_graph_sequence s ρ a b ha hb u f
    (exists_negativeNativeH1Graph_approximation s ρ a b ha hb u f hD)

/-- Exact graph-domain equality between the actual H2 realization and H1 pairs
whose actual first Dirac image is represented in H1. -/
theorem negativeNativeH2_graph_domain_iff
    (u : H1 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb)
    (f : H1 (F := Spin4.positiveSpinors)
      (V := V₊) I s.metric ρ a b ha hb) :
    (∃ z : HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
        I s.metric ρ a b ha hb,
      HermitianSectionH2.toH1 I s.metric ρ a b ha hb z = u ∧
        negativeNativeH2Dirac s ρ a b ha hb z = f) ↔
      negativeNativeH1Dirac s ρ a b ha hb u = inclusion I s.metric ρ a b ha hb f := by
  constructor
  · rintro ⟨z, rfl, rfl⟩
    exact (DFunLike.congr_fun (negativeNativeH1Dirac_eq_upstream s ρ a b ha hb)
      (HermitianSectionH2.toH1 I s.metric ρ a b ha hb z)).trans
      (negativeNativeH2Dirac_inclusion s ρ a b ha hb z).symm
  · intro hD
    exact (existsUnique_negativeNativeH2_of_H1_Dirac s ρ a b ha hb u f hD).exists

end Smoothability.SpinSpinCCompatibility
