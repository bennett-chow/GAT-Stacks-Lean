import Continuation.DiracWeakCutoff.LpSupportLimit
import Continuation.DiracL2Cutoff.ActualCutoffMaps
import Continuation.DiracFirstJetImage.CompactCutoffImage

/-! genuine completed cutoff values are AE supported
in the original compact coordinate image, for both chiralities. -/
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
private local instance cutoffL2Borel : MeasurableSpace M := borel M
private local instance cutoffL2BorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionL2 HermitianSectionH1 HermitianSectionChartL2

local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
variable (c d : M) (χ : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ s.smoothFrameLiftCover.cover d)

/-- The original positive L2 cutoff map has the actual cutoff's coordinate support. -/
theorem positiveNativeL2ChartValue_ae_support
    (u : Spin4.PositiveL2Space Cₛ s.metric) :
    ∀ᵐ y ∂(volume : Measure EuStd),
      y ∉ (fun x => toEuclidean (extChartAt I c x)) '' tsupport (χ : M → ℝ) →
        positiveNativeL2ChartValue s c d χ hc hd u y = 0 := by
  let K : Set EuStd :=
    (fun x => toEuclidean (extChartAt I c x)) '' tsupport (χ : M → ℝ)
  have hK : IsCompact K :=
    (Spin4.ChartCoefficientExtension4.compact_cutoff_image
      (C := Cₛ) c d (χ : M → ℝ) hc hd).1
  apply DiracWeakCutoff.ae_zero_off_of_dense hK.isClosed.measurableSet
    (Spin4.positiveSmoothEmbedding Cₛ s.metric)
    (Spin4.denseRange_positiveSmoothEmbedding Cₛ s.metric)
    (positiveNativeL2ChartValue s c d χ hc hd)
    (positiveNativeL2ChartValue s c d χ hc hd).continuous _ u
  intro ψ
  rw [positiveNativeL2ChartValue_smooth]
  have hsup : tsupport (chartCoordinatesLinear I c d χ (toSection I _ ψ)) ⊆ K :=
    pushed_tsupport_subset I c (isClosed_tsupport (χ : M → ℝ)).isCompact hc
      (cutoffCoordinates_tsupport I d χ (toSection I _ ψ))
  change ∀ᵐ y ∂(volume : Measure EuStd), y ∉ K →
    (chartCoordinates_memLp I c d χ.contMDiff hc hd (toSection I _ ψ)).toLp
      (chartCoordinatesLinear I c d χ (toSection I _ ψ)) y = 0
  filter_upwards [(chartCoordinates_memLp I c d χ.contMDiff hc hd
    (toSection I _ ψ)).coeFn_toLp] with y hy hyK
  rw [hy]
  exact image_eq_zero_of_notMem_tsupport (fun h => hyK (hsup h))

/-- The original negative L2 cutoff map has the actual cutoff's coordinate support. -/
theorem negativeNativeL2ChartValue_ae_support
    (u : Spin4.NegativeL2Space Cₛ s.metric) :
    ∀ᵐ y ∂(volume : Measure EuStd),
      y ∉ (fun x => toEuclidean (extChartAt I c x)) '' tsupport (χ : M → ℝ) →
        negativeNativeL2ChartValue s c d χ hc hd u y = 0 := by
  let K : Set EuStd :=
    (fun x => toEuclidean (extChartAt I c x)) '' tsupport (χ : M → ℝ)
  have hK : IsCompact K :=
    (Spin4.ChartCoefficientExtension4.compact_cutoff_image
      (C := Cₛ) c d (χ : M → ℝ) hc hd).1
  apply DiracWeakCutoff.ae_zero_off_of_dense hK.isClosed.measurableSet
    (Spin4.negativeSmoothEmbedding Cₛ s.metric)
    (Spin4.denseRange_negativeSmoothEmbedding Cₛ s.metric)
    (negativeNativeL2ChartValue s c d χ hc hd)
    (negativeNativeL2ChartValue s c d χ hc hd).continuous _ u
  intro ψ
  rw [negativeNativeL2ChartValue_smooth]
  have hsup : tsupport (chartCoordinatesLinear I c d χ (toSection I _ ψ)) ⊆ K :=
    pushed_tsupport_subset I c (isClosed_tsupport (χ : M → ℝ)).isCompact hc
      (cutoffCoordinates_tsupport I d χ (toSection I _ ψ))
  change ∀ᵐ y ∂(volume : Measure EuStd), y ∉ K →
    (chartCoordinates_memLp I c d χ.contMDiff hc hd (toSection I _ ψ)).toLp
      (chartCoordinatesLinear I c d χ (toSection I _ ψ)) y = 0
  filter_upwards [(chartCoordinates_memLp I c d χ.contMDiff hc hd
    (toSection I _ ψ)).coeFn_toLp] with y hy hyK
  rw [hy]
  exact image_eq_zero_of_notMem_tsupport (fun h => hyK (hsup h))

variable {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ s.smoothFrameLiftCover.cover (b j))
attribute [local instance] positiveEnergyH1Inner positiveEnergyL2Inner
  positiveEnergyTargetInner positiveEnergyH1Complete
  negativeEnergyH1Inner negativeEnergyL2Inner negativeEnergyTargetInner negativeEnergyH1Complete

/-- The verified H1/L2 factorization transfers the same actual support to H1. -/
theorem positiveNativeH1ChartValue_ae_support
    (u : HermitianSectionH1.H1 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb) :
    ∀ᵐ y ∂(volume : Measure EuStd),
      y ∉ (fun x => toEuclidean (extChartAt I c x)) '' tsupport (χ : M → ℝ) →
        positiveNativeH1ChartValue s ρ a b ha hb c d χ hc hd u y = 0 := by
  have h := positiveNativeL2ChartValue_ae_support s c d χ hc hd
    (inclusion I s.metric ρ a b ha hb u)
  have he := DFunLike.congr_fun
    (positiveNativeH1ChartValue_eq_L2_comp_inclusion s c d χ hc hd ρ a b ha hb) u
  exact (congrArg (fun v : Lp Spin4.positiveSpinors 2 (volume : Measure EuStd) =>
    ∀ᵐ y ∂volume,
      y ∉ (fun x => toEuclidean (extChartAt I c x)) '' tsupport (χ : M → ℝ) →
        v y = 0) he).mpr h

/-- The verified H1/L2 factorization transfers the same actual support to H1. -/
theorem negativeNativeH1ChartValue_ae_support
    (u : HermitianSectionH1.H1 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb) :
    ∀ᵐ y ∂(volume : Measure EuStd),
      y ∉ (fun x => toEuclidean (extChartAt I c x)) '' tsupport (χ : M → ℝ) →
        negativeNativeH1ChartValue s ρ a b ha hb c d χ hc hd u y = 0 := by
  have h := negativeNativeL2ChartValue_ae_support s c d χ hc hd
    (inclusion I s.metric ρ a b ha hb u)
  have he := DFunLike.congr_fun
    (negativeNativeH1ChartValue_eq_L2_comp_inclusion s c d χ hc hd ρ a b ha hb) u
  exact (congrArg (fun v : Lp Spin4.negativeSpinors 2 (volume : Measure EuStd) =>
    ∀ᵐ y ∂volume,
      y ∉ (fun x => toEuclidean (extChartAt I c x)) '' tsupport (χ : M → ℝ) →
        v y = 0) he).mpr h

end Smoothability.SpinSpinCCompatibility
