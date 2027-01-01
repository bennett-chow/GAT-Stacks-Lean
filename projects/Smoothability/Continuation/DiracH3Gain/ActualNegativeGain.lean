import Continuation.DiracH2LocalGraph.NegativeGlobalAssembly
import Continuation.DiracSmoothH3.ActualNegativeSmoothH3Bound
import Continuation.DiracH3Completion.H3Faithfulness
import Continuation.DiracH3Gain.HermitianCompletion

/-! Completed regularity gain for the actual native negative H2 Dirac graph.
The same original H2 graph approximation and smooth H3 estimate produce the
unique lift in the original H3 carrier, with a constant fixed before the pair. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology IndexTheory.Index.ComplexSmoothSections
namespace Smoothability.SpinSpinCCompatibility
attribute [local instance] energyResolventCompatibility_negative_norm
  energyResolventCompatibility_negative_inner energyResolventCompatibility_negative_real
  energyResolventCompatibility_positive_norm energyResolventCompatibility_positive_inner
  energyResolventCompatibility_positive_real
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
private local instance h3GainBorel : MeasurableSpace M := borel M
private local instance h3GainBorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))
attribute [local instance] negativeEnergyH1Inner negativeEnergyL2Inner
  negativeEnergyTargetInner negativeEnergyH1Complete
  positiveEnergyH1Inner positiveEnergyL2Inner positiveEnergyTargetInner positiveEnergyH1Complete

local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "Aₛ" => spinCConnectionForms s.smoothFrameLiftCover
local notation "qₛ" => metricCoframe s.smoothFrameLiftCover
local notation "hmₛ" => spinCCocycle_matchesCoframes s.smoothFrameLiftCover
local notation "Rₛ" => spinCFrameRegularity s.smoothFrameLiftCover
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "H₋" => HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "H₊" => HermitianSectionH2.H2 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "D₋" => Spin4.WeakDirac4.negativeTestOperator Aₛ s.metric qₛ hmₛ Rₛ

local notation "H3₋" => HermitianSectionH3.H3 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb

private def gainNegativeOutput : Spin4.NegativeSmoothL2 Cₛ s.metric →+ H₊ :=
  ((HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.positiveSpinors) (V := V₊)
    I s.metric ρ a b ha hb).comp D₋).toAddMonoidHom

/-- Every native negative H2 graph pair has a unique original H3 lift, with a
uniform estimate in the original H2 input and actual H2 image norms. -/
theorem exists_negativeNativeH3_gain :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : H₋) (f : H₊),
      negativeNativeH2Dirac s ρ a b ha hb u =
        HermitianSectionH2.toH1 (F := Spin4.positiveSpinors) (V := V₊)
          I s.metric ρ a b ha hb f →
      ∃! v : H3₋,
        HermitianSectionH3.toH2 (F := Spin4.negativeSpinors) (V := V₋)
          I s.metric ρ a b ha hb v = u ∧
        ‖v‖ ≤ C * (‖u‖ + ‖f‖) := by
  refine (exists_negativeSmoothH3_H2_graph_bound s ρ a b ha hb).elim ?_
  intro C hC
  refine ⟨C, hC.1, ?_⟩
  intro u f huf
  refine (exists_negativeNativeH2Graph_approximation s ρ a b ha hb u f huf).elim ?_
  intro ψ hψ
  exact HermitianSectionH3.exists_unique_lift_of_graph_sequence
    (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb
    (gainNegativeOutput s ρ a b ha hb) C hC.1 hC.2 ψ u f hψ.1 hψ.2

end Smoothability.SpinSpinCCompatibility
