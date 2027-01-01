import Continuation.DiracH2LocalGraph.ActualGraphApproximation
import Continuation.DiracH2SupportedGraph.ActualNegativeSupportedCauchy
import Continuation.DiracH2SupportedGraph.ActualPositiveSupportedCauchy
import Continuation.DiracSupportedGraph.ActualChartLocalization

/-! Supported coordinate Cauchy control produces actual local graph limits. -/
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


local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "Aₛ" => spinCConnectionForms s.smoothFrameLiftCover
local notation "qₛ" => metricCoframe s.smoothFrameLiftCover
local notation "hmₛ" => spinCCocycle_matchesCoframes s.smoothFrameLiftCover
local notation "Rₛ" => spinCFrameRegularity s.smoothFrameLiftCover
local notation "D₋" => Spin4.WeakDirac4.negativeTestOperator Aₛ s.metric qₛ hmₛ Rₛ

local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "H₊" => HermitianSectionH2.H2 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "H₋" => HermitianSectionH2.H2 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
/-- Original supported chart Cauchy control and the actual input chart limit
produce simultaneous original H2 limits and identify the input localization. -/
theorem negativeNativeH2LocalGraphApproximation_of_coordinateCauchy
    (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
    (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
    (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
    (η : C^∞⟮I, M; ℝ⟯)
    (hηc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
    (hηd : tsupport (η : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)
    (hηone : ∀ x ∈ tsupport (χ : M → ℝ), η x = 1)
    (u : H₋) (ψ : ℕ → Spin4.NegativeSmoothL2 Cₛ s.metric)
    (hs : ∀ n x, x ∈ tsupport (fun y => ‖toSection I _ (ψ n) y‖) → η x = 1)
    (hDs : ∀ n x, x ∈ tsupport (fun y => ‖toSection I _ (D₋ (ψ n)) y‖) → η x = 1)
    (hv : Tendsto (fun n => smoothChartL2 I s.metric c d η.contMDiff hηc hηd (ψ n))
      atTop (𝓝 (negativeNativeL2ChartValue s c d χ hc hd
        (HermitianSectionH2.inclusion I s.metric ρ a b ha hb u))))
    (hvj : ∀ j : Fin (Module.finrank ℝ E4), CauchySeq (fun n =>
      derivativeL2Linear I c d η.contMDiff hηc hηd (EuclideanSpace.single j 1)
        (toSection I _ (ψ n))))
    (hvij : ∀ i j : Fin (Module.finrank ℝ E4), CauchySeq (fun n =>
      HermitianSectionH2.secondDerivativeL2Linear I c d η.contMDiff hηc hηd
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) (toSection I _ (ψ n))))
    (hw : CauchySeq (fun n => smoothChartL2 I s.metric c d η.contMDiff hηc hηd (D₋ (ψ n))))
    (hwj : ∀ j : Fin (Module.finrank ℝ E4), CauchySeq (fun n =>
      derivativeL2Linear I c d η.contMDiff hηc hηd (EuclideanSpace.single j 1)
        (toSection I _ (D₋ (ψ n)))))
    (hwij : ∀ i j : Fin (Module.finrank ℝ E4), CauchySeq (fun n =>
      HermitianSectionH2.secondDerivativeL2Linear I c d η.contMDiff hηc hηd
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
        (toSection I _ (D₋ (ψ n))))) :
    negativeNativeH2LocalGraphApproximation s ρ a b ha hb χ u := by
  let : CompleteSpace H₊ := HermitianSectionH2.h2Complete
    (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb
  let : CompleteSpace H₋ := HermitianSectionH2.h2Complete
    (F := Spin4.negativeSpinors) (V := V₋) I s.metric ρ a b ha hb
  have hcv := negativeNativeH2_cauchy_of_supported_secondJets
    s ρ a b ha hb c d η hηc hηd ψ hs hv.cauchySeq hvj hvij
  have hcw := positiveNativeH2_cauchy_of_supported_secondJets
    s ρ a b ha hb c d η hηc hηd (fun n => D₋ (ψ n)) hDs hw hwj hwij
  have hL2 := negativeNativeL2_smooth_tendsto_localized
    s c d χ hc hd η hηc hηd hηone (HermitianSectionH2.inclusion I s.metric ρ a b ha hb u) ψ
    (Eventually.of_forall hs) hv
  let e : Spin4.NegativeSmoothL2 Cₛ s.metric →ₗ[ℂ] H₋ :=
    HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb
  let t : Spin4.NegativeSmoothL2 Cₛ s.metric → H₊ := fun φ =>
    HermitianSectionH2.smoothEmbeddingH2 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb (D₋ φ)
  let i : H₋ →L[ℂ] Spin4.NegativeL2Space Cₛ s.metric :=
    HermitianSectionH2.inclusion (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb
  have hlimits := DiracLocalGraph.exists_graph_limits_of_cauchy
    (S := Spin4.NegativeSmoothL2 Cₛ s.metric) (A := H₋) (B := H₊)
    (L := Spin4.NegativeL2Space Cₛ s.metric) e t i i.continuous
    ψ (negativeNativeL2Multiplier s χ (i u)) hcv hcw hL2
  exact ⟨ψ, hlimits⟩

end Smoothability.SpinSpinCCompatibility
