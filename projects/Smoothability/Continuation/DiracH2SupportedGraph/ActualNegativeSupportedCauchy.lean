import Continuation.DiracH2SupportedGraph.SupportedTwoJetCauchy
import Continuation.DiracSupportedGraph.SupportedLinearCauchy
import Continuation.DiracH2SupportedGraph.ActualNegativeSupportedBound
import Continuation.DiracSupportedGraph.FiniteJetConvergence
import Continuation.DiracSupportedGraph.SupportDifference
/-! Supported second-jet convergence controls the actual original H2 sequence. -/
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
private local instance supportedBoundBorel : MeasurableSpace M := borel M
private local instance supportedBoundBorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2
variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))
attribute [local instance] negativeEnergyH1Inner negativeEnergyL2Inner
  negativeEnergyTargetInner negativeEnergyH1Complete
  positiveEnergyH1Inner positiveEnergyL2Inner positiveEnergyTargetInner positiveEnergyH1Complete


open Spin4.ChartCoefficients4 Spin4.ChartCoefficientExtension4
open Spin4.FirstJetImage4 Spin4.CutoffSymbol4 FirstOrderGraphMollification
local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "Aₛ" => spinCConnectionForms s.smoothFrameLiftCover
local notation "qₛ" => metricCoframe s.smoothFrameLiftCover
local notation "hmₛ" => spinCCocycle_matchesCoframes s.smoothFrameLiftCover
local notation "Rₛ" => spinCFrameRegularity s.smoothFrameLiftCover
local notation "D₋" => Spin4.WeakDirac4.negativeTestOperator Aₛ s.metric qₛ hmₛ Rₛ


open Spin4.DiracChartEstimate4 Spin4.WeakChartTranspose4 ChartTestReconstruction
variable (c d : M) (η : C^∞⟮I, M; ℝ⟯)
  (hηc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
  (hηd : tsupport (η : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)

/-- A uniformly supported smooth sequence is Cauchy in the original H2 norm when
its actual value, first partials and all ordered second partials are Cauchy in L2. -/
theorem negativeNativeH2_cauchy_of_supported_secondJets
    (ψ : ℕ → Spin4.NegativeSmoothL2 Cₛ s.metric)
    (hηone : ∀ n x, x ∈ tsupport (fun y => ‖toSection I _ (ψ n) y‖) → η x = 1)
    (hv : CauchySeq (fun n => smoothChartL2 I s.metric c d η.contMDiff hηc hηd (ψ n)))
    (hd : ∀ j : Fin (Module.finrank ℝ E4), CauchySeq (fun n =>
      derivativeL2Linear I c d η.contMDiff hηc hηd (EuclideanSpace.single j 1)
        (toSection I _ (ψ n))))
    (hdd : ∀ i j : Fin (Module.finrank ℝ E4), CauchySeq (fun n =>
      HermitianSectionH2.secondDerivativeL2Linear I c d η.contMDiff hηc hηd
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) (toSection I _ (ψ n)))) :
    CauchySeq (fun n => HermitianSectionH2.smoothEmbeddingH2
      I s.metric ρ a b ha hb (ψ n)) :=
  DiracH2SupportedGraph.cauchy_of_supported_twoJet_bound
    (fun φ : Spin4.NegativeSmoothL2 Cₛ s.metric =>
      ∀ x ∈ tsupport (fun y => ‖toSection I _ φ y‖), η x = 1)
    (fun φ τ hφ hτ => DiracSupportedGraph.one_on_tsupport_norm_sub (η : M → ℝ)
      (fun x => toSection I _ φ x) (fun x => toSection I _ τ x) hφ hτ)
    (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb)
    (smoothChartL2 I s.metric c d η.contMDiff hηc hηd)
    (fun j φ => derivativeL2Linear I c d η.contMDiff hηc hηd
      (EuclideanSpace.single j 1) (toSection I _ φ))
    (fun i j φ => HermitianSectionH2.secondDerivativeL2Linear
      (F := Spin4.negativeSpinors) (V := VectorBundleCore.Fiber (Cₛ).negativeCore)
      I c d η.contMDiff hηc hηd (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
      (toSection I _ φ))
    (fun φ τ => map_sub (HermitianSectionH2.smoothEmbeddingH2 I s.metric ρ a b ha hb) φ τ)
    (fun φ τ => map_sub (smoothChartL2 I s.metric c d η.contMDiff hηc hηd) φ τ)
    (fun j φ τ => map_sub
      (derivativeL2Linear I c d η.contMDiff hηc hηd (EuclideanSpace.single j 1))
      (toSection I _ φ) (toSection I _ τ))
    (fun i j φ τ => map_sub
      (HermitianSectionH2.secondDerivativeL2Linear
        (F := Spin4.negativeSpinors) (V := VectorBundleCore.Fiber (Cₛ).negativeCore)
        I c d η.contMDiff hηc hηd (EuclideanSpace.single j 1) (EuclideanSpace.single i 1))
      (toSection I _ φ) (toSection I _ τ))
    (exists_negativeSupportedSmooth_H2_coordinate_bound s ρ a b ha hb c d η hηc hηd)
    ψ hηone hv hd hdd

end Smoothability.SpinSpinCCompatibility
