import Continuation.DiracH2LocalGraph.ActualPositiveConvergence
import Continuation.DiracH2LocalGraph.ActualGraphApproximation
import Continuation.DiracH2LocalGraph.CoordinateSecondConvergence
import Continuation.DiracH2WeakCutoff.ActualPositiveMollifier
import Continuation.DiracLocalGraph.GraphLimitExistence
import Continuation.DiracLocalGraph.PositiveScaleSequence
import Continuation.DiracLocalGraph.PositiveEuclideanChartTest
import Continuation.DiracLocalGraph.OuterCutoff
import Continuation.DiracLocalGraph.EuclideanKernel
import Continuation.DiracSupportedGraph.ActualPositiveSupportBuffer
import Continuation.DiracH2SupportedGraph.ActualPositiveSupportedCauchy
import Continuation.DiracH2SupportedGraph.ActualNegativeSupportedCauchy
import Continuation.DiracSupportedGraph.OuterCoefficientNeighborhood
import Continuation.DiracSupportedGraph.ActualChartLocalization

/-! Actual local simultaneous H2 approximation, with every analytic input produced. -/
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


open Spin4.ChartCoefficients4 Spin4.ChartCoefficientExtension4
open Spin4.FirstJetImage4 Spin4.CutoffSymbol4 FirstOrderGraphMollification
local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "Aₛ" => spinCConnectionForms s.smoothFrameLiftCover
local notation "qₛ" => metricCoframe s.smoothFrameLiftCover
local notation "hmₛ" => spinCCocycle_matchesCoframes s.smoothFrameLiftCover
local notation "Rₛ" => spinCFrameRegularity s.smoothFrameLiftCover
local notation "D₊" => Spin4.WeakDirac4.positiveTestOperator Aₛ s.metric qₛ hmₛ Rₛ

open Smoothability.DiracWeakCutoff Spin4.CompletedCutoff4
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "H₋" => HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "H₊" => HermitianSectionH2.H2 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
open Spin4.LocalGraph4 CoordinateSequenceConvergence

/-- Local graph approximation with a genuine outer cutoff. -/
theorem exists_positiveNativeH2_local_graph_approximation_of_outer
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
    (η : C^∞⟮I, M; ℝ⟯)
    (hηc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
    (hηd : tsupport (η : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
    (hη : ∀ᶠ x in 𝓝ˢ (tsupport (χ : M → ℝ)), η x = 1)
    (u : H₊) (f : H₋)
    (hD : positiveNativeH1Dirac s ρ a b ha hb
        (HermitianSectionH2.toH1 I s.metric ρ a b ha hb u) =
      inclusion I s.metric ρ a b ha hb (HermitianSectionH2.toH1 I s.metric ρ a b ha hb f)) :
    positiveNativeH2LocalGraphApproximation s ρ a b ha hb χ u := by
  let u₁ := HermitianSectionH2.toH1 I s.metric ρ a b ha hb u
  let f₁ := HermitianSectionH2.toH1 I s.metric ρ a b ha hb f
  let K := (fun x => toEuclidean (extChartAt I c x)) '' tsupport (χ : M → ℝ)
  have hK : IsCompact K := (compact_cutoff_image (C := Cₛ) c d (χ : M → ℝ) hc hd).1
  have hKΩ : K ⊆ chartCoefficientDomain (C := Cₛ) c d :=
    (compact_cutoff_image (C := Cₛ) c d (χ : M → ℝ) hc hd).2
  obtain ⟨Ω, hΩ, hχΩ, hΩd, hηΩ, he, _⟩ :=
    exists_open_extendedCoefficients_and_outer_agree
      Aₛ s.metric qₛ c d (χ : M → ℝ) (η : M → ℝ) hc hη hK hKΩ Subset.rfl
  obtain ⟨κ, hκ, hκc, _, hκn, hκm⟩ :=
    DiracLocalGraph.exists_euclidean_unit_mollifier (Module.finrank ℝ E4)
  obtain ⟨ε₀, hε₀, L, hL, hLΩ, hbuffer⟩ := positiveNativeCutoff_support_buffer
    s ρ a b ha hb c d χ hc hd hK hKΩ u₁ hΩ hχΩ hκ hκc
  obtain ⟨ε, hε, hεt⟩ := DiracLocalGraph.exists_positive_scale_sequence ε₀ hε₀
  let U := positiveNativeH1ChartValue s ρ a b ha hb c d χ hc hd u₁
  let v : ℕ → EuStd → Spin4.positiveSpinors :=
    fun n => L2ApproximateIdentity.mollify volume κ (ε n) U
  have hv (n : ℕ) : ContDiff ℝ ∞ (v n) := (hbuffer (ε n) (hε n).1 (hε n).2).1
  have hvL (n : ℕ) : tsupport (v n) ⊆ L :=
    (hbuffer (ε n) (hε n).1 (hε n).2).2.2.1.2
  have hvc (n : ℕ) : HasCompactSupport (v n) :=
    hL.of_isClosed_subset (isClosed_tsupport (v n)) (hvL n)
  have hvΩ (n : ℕ) : tsupport (v n) ⊆ Ω := (hvL n).trans hLΩ
  let ψ : ℕ → Spin4.PositiveSmoothL2 Cₛ s.metric :=
    fun n => positiveEuclideanChartTest s.metric c d hΩd (v n) (hv n) (hvc n) (hvΩ n)
  have hψ (n : ℕ) : chartCoordinatesLinear I c d (η : M → ℝ)
      (toSection I _ (ψ n)) = v n :=
    positiveEuclideanChartTest_coordinates s.metric c d hΩd (v n)
      (hv n) (hvc n) (hvΩ n) (η : M → ℝ) hηΩ
  have hs (n : ℕ) (x : M) (hx : x ∈ tsupport (fun y => ‖toSection I _ (ψ n) y‖)) :
      η x = 1 := by
    obtain ⟨y, hy, rfl⟩ := positiveEuclideanChartTest_tsupport
      s.metric c d hΩd (v n) (hv n) (hvc n) (hvΩ n) hx
    exact hηΩ y (hvΩ n hy)
  have hDs (n : ℕ) (x : M)
      (hx : x ∈ tsupport (fun y => ‖toSection I _ (D₊ (ψ n)) y‖)) : η x = 1 := by
    obtain ⟨y, hy, rfl⟩ := positiveEuclideanChartTest_dirac_tsupport
      Aₛ s.metric qₛ hmₛ Rₛ c d hΩd (v n) (hv n) (hvc n) (hvΩ n) hx
    exact hηΩ y (hvΩ n hy)
  let pa := fun j => extendedPositiveCoefficient Aₛ s.metric qₛ c d hK hKΩ (some j)
  let pb := extendedPositiveCoefficient Aₛ s.metric qₛ c d hK hKΩ none
  let dirs := fun j : Fin (Module.finrank ℝ E4) => EuclideanSpace.single j (1 : ℝ)
  let w := fun n => IndexTheory.Index.FirstOrderGraphMollification.firstOrder pa pb dirs (v n)
  have hDψ (n : ℕ) : chartCoordinatesLinear I c d (η : M → ℝ)
      (toSection I _ (D₊ (ψ n))) = w n :=
    positiveEuclideanChartTest_dirac_coordinates Aₛ s.metric qₛ hmₛ Rₛ c d hΩd
      (v n) (hv n) (hvc n) (hvΩ n) (η : M → ℝ) hηΩ hK hKΩ
      (fun y hy k => (he y hy k).1)
  have hlimits := positiveNativeH2Cutoff_mollifier_limits
    s ρ a b ha hb c d χ η hc hd hηc hηd hη hK hKΩ Subset.rfl u f hD hκ hκc hκn hκm
  have hinput := tendsto_coordinate_firstJets_of_eLpNorm_sub
    I s.metric c d η.contMDiff hηc hηd ψ v hψ U
    (fun j => positiveNativeH1ChartDerivative s ρ a b ha hb c d χ hc hd j u₁)
    (hlimits.1.comp hεt) (fun j => (hlimits.2.1 j).comp hεt)
  have houtput := tendsto_coordinate_firstJets_of_eLpNorm_sub
    I s.metric c d η.contMDiff hηc hηd (fun n => D₊ (ψ n)) w hDψ
    (positiveNativeCutoffForcing s ρ a b ha hb c d χ η hc hd hηc hηd hK hKΩ u₁ f₁)
    (fun j => positiveNativeCutoffForcingPartial
      s ρ a b ha hb c d χ η hc hd hηc hηd hK hKΩ j u₁ f₁)
    (hlimits.2.2.2.1.comp hεt) (fun j => (hlimits.2.2.2.2.1 j).comp hεt)
  have hinput2 (i j : Fin (Module.finrank ℝ E4)) :=
    CoordinateSecondConvergence.tendsto_secondDerivativeL2_of_eLpNorm_sub
      I s.metric c d η.contMDiff hηc hηd ψ v hψ (dirs j) (dirs i)
      (positiveNativeH2ChartSecondDerivative s ρ a b ha hb c d χ hc hd j i u)
      ((hlimits.2.2.1 j i).comp hεt)
  have houtput2 (i j : Fin (Module.finrank ℝ E4)) :=
    CoordinateSecondConvergence.tendsto_secondDerivativeL2_of_eLpNorm_sub
      I s.metric c d η.contMDiff hηc hηd (fun n => D₊ (ψ n)) w hDψ (dirs j) (dirs i)
      (positiveNativeH2CutoffForcingSecondPartial
        s ρ a b ha hb c d χ η hc hd hηc hηd hK hKΩ j i u f)
      ((hlimits.2.2.2.2.2 j i).comp hεt)
  have hηone : ∀ x ∈ tsupport (χ : M → ℝ), η x = 1 :=
    fun x hx => (eventually_nhdsSet_iff_forall.mp hη x hx).self_of_nhds
  have hUeq : U = positiveNativeL2ChartValue s c d χ hc hd
      (HermitianSectionH2.inclusion (F := Spin4.positiveSpinors) (V := V₊)
        I s.metric ρ a b ha hb u) :=
    DFunLike.congr_fun (positiveNativeH1ChartValue_eq_L2_comp_inclusion
      s c d χ hc hd ρ a b ha hb) u₁
  exact positiveNativeH2LocalGraphApproximation_of_coordinateCauchy
    s ρ a b ha hb c d χ hc hd η hηc hηd hηone u ψ hs hDs
    (hUeq ▸ hinput.1) (fun j => (hinput.2 j).cauchySeq)
    (fun i j => (hinput2 i j).cauchySeq) houtput.1.cauchySeq
    (fun j => (houtput.2 j).cauchySeq) (fun i j => (houtput2 i j).cauchySeq)

/-- An actual original H2 Dirac pair has a local smooth graph approximation.
Both limits are in the original H2 spaces; the input limit is the actual L2 cutoff. -/
theorem exists_positiveNativeH2_local_graph_approximation
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
    (u : H₊) (f : H₋)
    (hD : positiveNativeH1Dirac s ρ a b ha hb
        (HermitianSectionH2.toH1 I s.metric ρ a b ha hb u) =
      inclusion I s.metric ρ a b ha hb (HermitianSectionH2.toH1 I s.metric ρ a b ha hb f)) :
    positiveNativeH2LocalGraphApproximation s ρ a b ha hb χ u := by
  obtain ⟨η, hηc, hηd, hη, _, _⟩ := exists_native_outer_chart_cutoff s c d χ hc hd
  exact exists_positiveNativeH2_local_graph_approximation_of_outer
    s ρ a b ha hb c d χ hc hd η hηc hηd hη u f hD

end Smoothability.SpinSpinCCompatibility
