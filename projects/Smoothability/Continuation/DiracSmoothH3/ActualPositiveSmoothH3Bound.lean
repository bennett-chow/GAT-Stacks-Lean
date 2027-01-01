import Continuation.DiracSmoothH3.ActualPositiveThirdBound
import Continuation.DiracSmoothH2.FiniteSumBound

/-! Actual finite third-coordinate aggregation and original smooth H3 lower estimate.
The native smooth Dirac and unchanged original H2/H3 norms are retained.
No completed H3 operator or weak regularity gain is asserted. -/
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
private local instance smoothH3Borel : MeasurableSpace M := borel M
private local instance smoothH3BorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))
attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete
  negativeEnergyH1Inner negativeEnergyL2Inner negativeEnergyTargetInner negativeEnergyH1Complete


open Spin4.ChartCoefficients4 Spin4.ChartCoefficientExtension4
open Spin4.FirstJetImage4 Spin4.CutoffSymbol4 FirstOrderGraphMollification
local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "Aₛ" => spinCConnectionForms s.smoothFrameLiftCover
local notation "qₛ" => metricCoframe s.smoothFrameLiftCover
local notation "hmₛ" => spinCCocycle_matchesCoframes s.smoothFrameLiftCover
local notation "Rₛ" => spinCFrameRegularity s.smoothFrameLiftCover
local notation "D₊" => Spin4.WeakDirac4.positiveTestOperator Aₛ s.metric qₛ hmₛ Rₛ


/-- All defining ordered third coordinates have one uniform unaveraged sum bound. -/
theorem exists_positiveThirdJetSum_H2_graph_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ψ : Spin4.PositiveSmoothL2 Cₛ s.metric,
      (∑ ji : J × (Fin (Module.finrank ℝ E4) ×
          (Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4))),
        ‖HermitianSectionH3.thirdDerivativeL2Linear I (a ji.1) (b ji.1)
          (ρ ji.1).contMDiff (ha ji.1) (hb ji.1)
          (EuclideanSpace.single ji.2.1 1) (EuclideanSpace.single ji.2.2.1 1)
          (EuclideanSpace.single ji.2.2.2 1) (toSection I _ ψ)‖) ≤
        B * (‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖ +
          ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb (D₊ ψ)‖) := by
  apply DiracSmoothH2.exists_finite_sum_bound
  intro ji
  exact exists_positiveThirdCoordinate_H2_Dirac_bound s ρ a b ha hb
    (a ji.1) (b ji.1) ⟨ρ ji.1, (ρ ji.1).contMDiff⟩ (ha ji.1) (hb ji.1)
    (EuclideanSpace.single ji.2.1 1) (EuclideanSpace.single ji.2.2.1 1)
    (EuclideanSpace.single ji.2.2.2 1) (by simp) (by simp) (by simp)

/-- A smooth lower estimate for the literal original H3, with actual native H2 image norm. -/
theorem exists_positiveSmoothH3_H2_graph_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ψ : Spin4.PositiveSmoothL2 Cₛ s.metric,
      ‖HermitianSectionH3.smoothEmbeddingH3
        (F := Spin4.positiveSpinors) (V := VectorBundleCore.Fiber (Cₛ).positiveCore)
        I s.metric ρ a b ha hb ψ‖ ≤
        B * (‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖ +
          ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb (D₊ ψ)‖) := by
  apply DiracSmoothH2.exists_norm_bound_of_finite_sum
    (fun ψ => ‖HermitianSectionH3.smoothEmbeddingH3
        (F := Spin4.positiveSpinors) (V := VectorBundleCore.Fiber (Cₛ).positiveCore)
        I s.metric ρ a b ha hb ψ‖)
    (fun ψ => ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb ψ‖)
    (fun ψ => ‖HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb (D₊ ψ)‖)
    (fun ψ => ∑ ji : J × (Fin (Module.finrank ℝ E4) ×
        (Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4))),
      ‖HermitianSectionH3.thirdDerivativeL2Linear I (a ji.1) (b ji.1)
        (ρ ji.1).contMDiff (ha ji.1) (hb ji.1)
        (EuclideanSpace.single ji.2.1 1) (EuclideanSpace.single ji.2.2.1 1)
        (EuclideanSpace.single ji.2.2.2 1) (toSection I _ ψ)‖)
  · exact fun _ => norm_nonneg _
  · exact SmoothH3Assembly.smoothEmbeddingH3_norm_le_H2_add_thirdJets
      (F := Spin4.positiveSpinors) (V := VectorBundleCore.Fiber (Cₛ).positiveCore)
        I s.metric ρ a b ha hb
  · exact exists_positiveThirdJetSum_H2_graph_bound s ρ a b ha hb

end Smoothability.SpinSpinCCompatibility
