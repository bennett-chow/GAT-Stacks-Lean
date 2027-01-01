import Continuation.DiracEndpointKernel.ActualPositiveKernel
import Continuation.DiracEndpointKernel.LiftedSeries
import Continuation.DiracEndpointKernel.PolynomialSeries
import Continuation.DiracSpectralEndpoint.ActualPositiveEndpoint
import Continuation.DiracHeatKernel.ActualPositiveKernel
import Continuation.DiracSpectralEndpoint.FiberPairing
import Continuation.DiracNativeApproximation.All
import Continuation.DiracHeatKernelAction.HermitianPairing
import Continuation.DiracHeatKernel.ActualPositiveModes
import Continuation.DiracH3Continuity.ActualPositiveContinuity
import Continuation.DiracResidualContinuity.ChiralContinuity

/-! Recover the original H3 endpoint and its actual spectral kernel values. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index
open DifferentialGeometry.Integral.Measure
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
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] (s : TangentSpinLift I M)
private local instance nativeH3EvaluationBorel : MeasurableSpace M := borel M
private local instance nativeH3EvaluationBorelSpace : BorelSpace M := ⟨rfl⟩
open HermitianSectionH1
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
local notation "W₊" => HermitianSectionH3.H3 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "W₋" => HermitianSectionH3.H3 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb

private local instance positiveFiberComplete (x : M) : CompleteSpace (V₊ x) := by
  let : FiniteDimensional ℂ (V₊ x) :=
    VectorBundle.finiteDimensional ℂ Spin4.positiveSpinors V₊ x
  exact FiniteDimensional.complete ℂ (V₊ x)

private local instance positiveH3NormedAddCommGroup : NormedAddCommGroup W₊ := inferInstance
private local instance positiveH3SeminormedAddCommGroup : SeminormedAddCommGroup W₊ :=
  (positiveH3NormedAddCommGroup s ρ a b ha hb).toSeminormedAddCommGroup

private local instance positiveH3BoundedSMul : IsBoundedSMul ℂ W₊ :=
  @NormedSpace.toIsBoundedSMul ℂ W₊ _
    (positiveH3SeminormedAddCommGroup s ρ a b ha hb)
    (HermitianSectionH3.originalNormedSpace (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb)

local notation "j₃" => HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb
local notation "S" => Fin 4 → ℂ
private abbrev consumerSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
attribute [local instance] consumerSpinorNorm
private abbrev consumerSpinorRealSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
attribute [local instance] consumerSpinorRealSpace
private local instance consumerSpinorComplexSpace (x : M) : NormedSpace ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ S)
private local instance consumerSpinorTower (x : M) :
    IsScalarTower ℝ ℂ (s.spinorCore.Fiber x) := inferInstanceAs (IsScalarTower ℝ ℂ S)
private local instance consumerSpinorFinite (x : M) : FiniteDimensional ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℂ S)
private local instance consumerSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance consumerSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance consumerSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle


private local instance positiveH3AddCommGroup : AddCommGroup W₊ :=
  (positiveH3NormedAddCommGroup s ρ a b ha hb).toAddCommGroup
private local instance positiveH3AddCommMonoid : AddCommMonoid W₊ :=
  (positiveH3AddCommGroup s ρ a b ha hb).toAddCommMonoid
private local instance positiveH3TopologicalSpace : TopologicalSpace W₊ :=
  (positiveH3NormedAddCommGroup s ρ a b ha hb).toMetricSpace.toUniformSpace.toTopologicalSpace

private local instance positiveH3ComplexNormedSpace : NormedSpace ℂ W₊ :=
  HermitianSectionH3.originalNormedSpace (F := Spin4.positiveSpinors) (V := V₊)
    I s.metric ρ a b ha hb
private local instance positiveH3ComplexModule : Module ℂ W₊ :=
  (positiveH3ComplexNormedSpace s ρ a b ha hb).toModule
private local instance positiveH3ComplexSMul : SMul ℂ W₊ :=
  (positiveH3ComplexModule s ρ a b ha hb).toSMul
private local instance positiveH3ComplexContinuousSMul : ContinuousSMul ℂ W₊ :=
  IsBoundedSMul.continuousSMul
private local instance positiveH3Complete :
    @CompleteSpace W₊
      (positiveH3NormedAddCommGroup s ρ a b ha hb).toMetricSpace.toUniformSpace := by
  let : CompleteSpace Spin4.positiveSpinors := FiniteDimensional.complete ℂ Spin4.positiveSpinors
  exact HermitianSectionH3.h3Complete (F := Spin4.positiveSpinors) (V := V₊)
    I s.metric ρ a b ha hb

/-- The original H3 difference bound implies a uniform original fiber remainder bound.
The evaluation constant is chosen before the time, source, input and endpoint. -/
theorem exists_positiveDiracEndpoint_remainder_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : ℝ), 0 < t → ∀ (x : M) (v : V₊ x) (w : W₊),
      (∀ j : positiveDiracEnergyMode s ρ a b ha hb,
        (positiveDiracEnergyEigenbasis s ρ a b ha hb).repr (j₃ w) j =
          (Real.exp (-positiveDiracEnergyRate s ρ a b ha hb j * t) : ℂ) *
            inner ℂ (positiveDiracEnergyModeSection s ρ a b ha hb j x) v) →
      ∀ (ψ : s.SmoothSpinorL2) (A : ℝ),
        ‖HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.positiveSpinors) (V := V₊)
          I s.metric ρ a b ha hb (positiveNativeSmoothL2Projection s ψ) - w‖ ≤ A →
        ∀ y : M,
          ‖positiveNativeSpinorProjection s y (s.toSpinorSection ψ y) -
            positiveDiracHeatKernel s ρ a b ha hb t y x v‖ ≤ K * A := by
  refine (positiveNativeH3Evaluation_bound s ρ a b ha hb).elim ?_
  intro K hK
  refine ⟨K, hK.1, ?_⟩
  intro t ht x v w hw ψ A hA y
  let z : W₊ := HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.positiveSpinors) (V := V₊)
    I s.metric ρ a b ha hb (positiveNativeSmoothL2Projection s ψ)
  have hz : positiveNativeH3Evaluation s ρ a b ha hb y z =
      positiveNativeSpinorProjection s y (s.toSpinorSection ψ y) :=
    positiveNativeH3Evaluation_smooth s ρ a b ha hb (positiveNativeSmoothL2Projection s ψ) y
  have he : positiveNativeH3Evaluation s ρ a b ha hb y (z - w) =
      positiveNativeSpinorProjection s y (s.toSpinorSection ψ y) -
        positiveDiracHeatKernel s ρ a b ha hb t y x v :=
    ((positiveNativeH3Evaluation s ρ a b ha hb y).map_sub z w).trans
      (congrArg₂ (fun u v : V₊ y => u - v) hz
        (positiveDiracEndpoint_evaluation_eq_kernel s ρ a b ha hb ht x v w hw y))
  exact (congrArg norm he).symm.le.trans
    ((hK.2 y (z - w)).trans (mul_le_mul_of_nonneg_left hA hK.1))

end Smoothability.SpinSpinCCompatibility
