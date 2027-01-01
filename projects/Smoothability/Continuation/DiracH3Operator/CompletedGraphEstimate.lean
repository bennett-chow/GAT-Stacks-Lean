import Continuation.DiracH3Operator.ActualH3Dirac
import Continuation.DiracH3Gain.All

/-! The original completed H3 norm satisfies the native graph estimate on all of H3. -/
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
attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete
  negativeEnergyH1Inner negativeEnergyL2Inner negativeEnergyTargetInner negativeEnergyH1Complete

local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "Aₛ" => spinCConnectionForms s.smoothFrameLiftCover
local notation "qₛ" => metricCoframe s.smoothFrameLiftCover
local notation "hmₛ" => spinCCocycle_matchesCoframes s.smoothFrameLiftCover
local notation "Rₛ" => spinCFrameRegularity s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "H₊" => HermitianSectionH2.H2 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "H₋" => HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "D₊" => Spin4.WeakDirac4.positiveTestOperator Aₛ s.metric qₛ hmₛ Rₛ
local notation "D₋" => Spin4.WeakDirac4.negativeTestOperator Aₛ s.metric qₛ hmₛ Rₛ

local notation "H3₊" => HermitianSectionH3.H3 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb

local notation "H3₋" => HermitianSectionH3.H3 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb

/-- The native positive graph estimate holds on the entire original H3 carrier. -/
theorem exists_positiveNativeH3_graph_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : H3₊, ‖v‖ ≤ C *
      (‖HermitianSectionH3.toH2 (F := Spin4.positiveSpinors) (V := V₊)
        I s.metric ρ a b ha hb v‖ + ‖positiveNativeH3Dirac s ρ a b ha hb v‖) := by
  refine (exists_positiveNativeH3_gain s ρ a b ha hb).elim fun C hC => ?_
  refine ⟨C, hC.1, ?_⟩
  intro v
  have hpair := hC.2
    (HermitianSectionH3.toH2 (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb v)
    (positiveNativeH3Dirac s ρ a b ha hb v)
    (positiveNativeH3Dirac_toH1 s ρ a b ha hb v).symm
  refine hpair.exists.elim fun w hw => ?_
  have heq : w = v := HermitianSectionH3.toH2_injective
    (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb hw.1
  exact (congrArg norm heq).symm.trans_le hw.2

/-- The native negative graph estimate holds on the entire original H3 carrier. -/
theorem exists_negativeNativeH3_graph_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : H3₋, ‖v‖ ≤ C *
      (‖HermitianSectionH3.toH2 (F := Spin4.negativeSpinors) (V := V₋)
        I s.metric ρ a b ha hb v‖ + ‖negativeNativeH3Dirac s ρ a b ha hb v‖) := by
  refine (exists_negativeNativeH3_gain s ρ a b ha hb).elim fun C hC => ?_
  refine ⟨C, hC.1, ?_⟩
  intro v
  have hpair := hC.2
    (HermitianSectionH3.toH2 (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb v)
    (negativeNativeH3Dirac s ρ a b ha hb v)
    (negativeNativeH3Dirac_toH1 s ρ a b ha hb v).symm
  refine hpair.exists.elim fun w hw => ?_
  have heq : w = v := HermitianSectionH3.toH2_injective
    (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb hw.1
  exact (congrArg norm heq).symm.trans_le hw.2

end Smoothability.SpinSpinCCompatibility
