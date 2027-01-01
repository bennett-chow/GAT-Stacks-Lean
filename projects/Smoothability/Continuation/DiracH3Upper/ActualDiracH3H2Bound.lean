import Continuation.DiracH3Upper.ActualPositiveOutputCoordinate
import Continuation.DiracH3Upper.ActualNegativeOutputCoordinate
import Continuation.DiracH2Upper.ActualDiracH2H1Bound
import Continuation.DiracSmoothH2.H2NormAssembly

/-! Native chiral smooth Dirac bounds from the original H3 norm to the original H2 norm. -/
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
private local instance diracH2H1Borel : MeasurableSpace M := borel M
private local instance diracH2H1BorelSpace : BorelSpace M := ⟨rfl⟩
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
local notation "D₋" => Spin4.WeakDirac4.negativeTestOperator Aₛ s.metric qₛ hmₛ Rₛ


local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)

/-- The actual native positive smooth Dirac is bounded from original H3 to opposite H2. -/
theorem exists_positiveSmoothDirac_H3_H2_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Spin4.PositiveSmoothL2 Cₛ s.metric,
      ‖HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.negativeSpinors) (V := V₋)
        I s.metric ρ a b ha hb (D₊ ψ)‖ ≤
        C * ‖HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.positiveSpinors) (V := V₊)
          I s.metric ρ a b ha hb ψ‖ := by
  exact Smoothability.DiracH2Upper.exists_finite_output_bound
    (S := Spin4.PositiveSmoothL2 Cₛ s.metric)
    (K := J × (Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4)))
    (fun ψ => ‖HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb ψ‖)
    (fun ψ => ‖HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb ψ‖)
    (fun ψ => ‖HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb (D₊ ψ)‖)
    (fun ψ => ‖smoothEmbeddingH1 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb (D₊ ψ)‖)
    (fun ji ψ => ‖HermitianSectionH2.secondDerivativeL2Linear
      (F := Spin4.negativeSpinors) (V := V₋) I (a ji.1) (b ji.1) (ρ ji.1).contMDiff
      (ha ji.1) (hb ji.1) (EuclideanSpace.single ji.2.1 1) (EuclideanSpace.single ji.2.2 1)
      (toSection I _ (D₊ ψ))‖)
    (fun ψ => H3JetNorm.smooth_H2_le_H3 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb ψ)
    (exists_positiveSmoothDirac_H2_H1_bound s ρ a b ha hb)
    (fun ji => exists_positiveOutputSecondCoordinate_H3_bound s ρ a b ha hb ji.1 ji.2.1 ji.2.2)
    (fun ψ => SmoothH2Assembly.smoothEmbeddingH2_norm_le_H1_add_secondJets
      (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb (D₊ ψ))

/-- The actual native negative smooth Dirac is bounded from original H3 to opposite H2. -/
theorem exists_negativeSmoothDirac_H3_H2_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Spin4.NegativeSmoothL2 Cₛ s.metric,
      ‖HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.positiveSpinors) (V := V₊)
        I s.metric ρ a b ha hb (D₋ ψ)‖ ≤
        C * ‖HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.negativeSpinors) (V := V₋)
          I s.metric ρ a b ha hb ψ‖ := by
  exact Smoothability.DiracH2Upper.exists_finite_output_bound
    (S := Spin4.NegativeSmoothL2 Cₛ s.metric)
    (K := J × (Fin (Module.finrank ℝ E4) × Fin (Module.finrank ℝ E4)))
    (fun ψ => ‖HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb ψ‖)
    (fun ψ => ‖HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb ψ‖)
    (fun ψ => ‖HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb (D₋ ψ)‖)
    (fun ψ => ‖smoothEmbeddingH1 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb (D₋ ψ)‖)
    (fun ji ψ => ‖HermitianSectionH2.secondDerivativeL2Linear
      (F := Spin4.positiveSpinors) (V := V₊) I (a ji.1) (b ji.1) (ρ ji.1).contMDiff
      (ha ji.1) (hb ji.1) (EuclideanSpace.single ji.2.1 1) (EuclideanSpace.single ji.2.2 1)
      (toSection I _ (D₋ ψ))‖)
    (fun ψ => H3JetNorm.smooth_H2_le_H3 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb ψ)
    (exists_negativeSmoothDirac_H2_H1_bound s ρ a b ha hb)
    (fun ji => exists_negativeOutputSecondCoordinate_H3_bound s ρ a b ha hb ji.1 ji.2.1 ji.2.2)
    (fun ψ => SmoothH2Assembly.smoothEmbeddingH2_norm_le_H1_add_secondJets
      (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb (D₋ ψ))

end Smoothability.SpinSpinCCompatibility
