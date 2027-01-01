import Continuation.DiracH2Operator.ActualH2Dirac
import Continuation.SpinCCompatibility.NativeNamedChoiceCompatibility

/-! The new completed operator agrees with the existing native H1 Dirac. -/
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
private local instance nativeH2Borel : MeasurableSpace M := borel M
private local instance nativeH2BorelSpace : BorelSpace M := ⟨rfl⟩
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



/-- The H2 extension commutes with the existing native H1-to-L2 operator. -/
theorem positiveNativeH2Dirac_nativeH1_square :
    (inclusion I s.metric ρ a b ha hb).comp (positiveNativeH2Dirac s ρ a b ha hb) =
      (positiveNativeH1Dirac s ρ a b ha hb).comp
        (HermitianSectionH2.toH1 I s.metric ρ a b ha hb) := by
  apply ContinuousLinearMap.ext
  intro u
  exact (positiveNativeH2Dirac_inclusion s ρ a b ha hb u).trans
    (DFunLike.congr_fun (positiveNativeH1Dirac_eq_upstream s ρ a b ha hb).symm
      (HermitianSectionH2.toH1 I s.metric ρ a b ha hb u))

/-- The H2 extension commutes with the existing native H1-to-L2 operator. -/
theorem negativeNativeH2Dirac_nativeH1_square :
    (inclusion I s.metric ρ a b ha hb).comp (negativeNativeH2Dirac s ρ a b ha hb) =
      (negativeNativeH1Dirac s ρ a b ha hb).comp
        (HermitianSectionH2.toH1 I s.metric ρ a b ha hb) := by
  apply ContinuousLinearMap.ext
  intro u
  exact (negativeNativeH2Dirac_inclusion s ρ a b ha hb u).trans
    (DFunLike.congr_fun (negativeNativeH1Dirac_eq_upstream s ρ a b ha hb).symm
      (HermitianSectionH2.toH1 I s.metric ρ a b ha hb u))

end Smoothability.SpinSpinCCompatibility
