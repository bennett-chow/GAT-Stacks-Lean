import Continuation.DiracWeakCutoff.All
import Continuation.DiracH1GraphMollifier.H1GraphSupport
import Continuation.DiracL2Cutoff.All
import Continuation.DiracNegativeFirstJetImage.ActualNegativeCorrectionBound
import Continuation.SpinCCompatibility.NativeTestCompatibility

/-! Actual mollified cutoff tests and their images have one compact support buffer. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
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
private local instance weakCutoffBorel : MeasurableSpace M := borel M
private local instance weakCutoffBorelSpace : BorelSpace M := ⟨rfl⟩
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

open Smoothability.DiracWeakCutoff Spin4.CompletedCutoff4
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "H₊" => HermitianSectionH1.H1 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "H₋" => HermitianSectionH1.H1 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
variable (c d : M) (χ η : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
  (hηc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
  (hηd : tsupport (η : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
  (hη : ∀ᶠ x in 𝓝ˢ (tsupport (χ : M → ℝ)), η x = 1)
  {K : Set EuStd} (hK : IsCompact K)
  (hKΩ : K ⊆ chartCoefficientDomain
    (C := spinCCocycle s.smoothFrameLiftCover) c d)
  (hχK : (fun x => toEuclidean (extChartAt I c x)) '' tsupport (χ : M → ℝ) ⊆ K)
local notation "pa" => (fun j : Fin (Module.finrank ℝ E4) =>
  extendedNegativeCoefficient Aₛ s.metric qₛ c d hK hKΩ (some j))
local notation "pb" => extendedNegativeCoefficient Aₛ s.metric qₛ c d hK hKΩ none
local notation "Bχ" => negativeExtended (C := Cₛ) s.metric qₛ χ c d hK hKΩ
local notation "hBχ" => And.left (negativeExtended_properties Aₛ s.metric qₛ Rₛ χ c d hK hKΩ)
local notation "hBχc" =>
  And.left (And.right (negativeExtended_properties Aₛ s.metric qₛ Rₛ χ c d hK hKΩ))

/-- The actual local mollifier and its actual extended operator image are smooth,
L2 with all first partials, and supported in one produced compact chart buffer. -/
theorem negativeNativeCutoff_support_buffer (u : H₋)
    {Ω : Set EuStd} (hΩ : IsOpen Ω)
    (hχO : (fun x => toEuclidean (extChartAt I c x)) '' tsupport (χ : M → ℝ) ⊆ Ω)
    {κ : EuStd → ℝ} (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ L : Set EuStd, IsCompact L ∧ L ⊆ Ω ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        let dirs := fun j : Fin (Module.finrank ℝ E4) => EuclideanSpace.single j (1 : ℝ)
        let v := IndexTheory.Index.L2ApproximateIdentity.mollify volume κ ε
          (negativeNativeH1ChartValue s ρ a b ha hb c d χ hc hd u)
        let g := IndexTheory.Index.FirstOrderGraphMollification.firstOrder pa pb dirs v
        ContDiff ℝ ∞ v ∧ ContDiff ℝ ∞ g ∧
        (MemLp v 2 volume ∧ tsupport v ⊆ L) ∧
        (MemLp g 2 volume ∧ tsupport g ⊆ L) ∧
        ∀ j,
          (MemLp (fun x => fderiv ℝ v x (dirs j)) 2 volume ∧
            tsupport (fun x => fderiv ℝ v x (dirs j)) ⊆ L) ∧
          (MemLp (fun x => fderiv ℝ g x (dirs j)) 2 volume ∧
            tsupport (fun x => fderiv ℝ g x (dirs j)) ⊆ L) := by
  have hK₀ := (compact_cutoff_image (C := Cₛ) c d (χ : M → ℝ) hc hd).1
  exact H1GraphSupport.exists_mollified_graph_first_jet_support_buffer
    (negativeNativeH1ChartValue s ρ a b ha hb c d χ hc hd u)
    (fun j => (extendedNegativeCoefficient_properties Aₛ s.metric qₛ Rₛ c d hK hKΩ
      (some j)).1)
    (extendedNegativeCoefficient_properties Aₛ s.metric qₛ Rₛ c d hK hKΩ none).1
    hK₀ hΩ hχO (negativeNativeH1ChartValue_ae_support
      s c d χ hc hd ρ a b ha hb u) hκ hκc

end Smoothability.SpinSpinCCompatibility
