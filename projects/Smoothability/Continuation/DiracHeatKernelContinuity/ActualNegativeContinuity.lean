import Continuation.DiracHeatKernelContinuity.KernelRowContinuity
import Continuation.DiracH3Continuity.ActualNegativeContinuity
import Continuation.DiracHeatKernel.ActualNegativeKernel

/-! Continuous original negative heat-kernel rows on completed H3 and smooth sections. -/
noncomputable section
open Bundle Set MeasureTheory IndexTheory.Index
open DifferentialGeometry.Integral.Measure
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
attribute [local instance] negativeEnergyH1Inner negativeEnergyL2Inner
  negativeEnergyTargetInner negativeEnergyH1Complete
  positiveEnergyH1Inner positiveEnergyL2Inner positiveEnergyTargetInner positiveEnergyH1Complete

local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "W₋" => HermitianSectionH3.H3 (F := Spin4.negativeSpinors) (V := V₋)
  I s.metric ρ a b ha hb
local notation "W₊" => HermitianSectionH3.H3 (F := Spin4.positiveSpinors) (V := V₊)
  I s.metric ρ a b ha hb

private local instance negativeFiberComplete (x : M) : CompleteSpace (V₋ x) := by
  let : FiniteDimensional ℂ (V₋ x) :=
    VectorBundle.finiteDimensional ℂ Spin4.negativeSpinors V₋ x
  exact FiniteDimensional.complete ℂ (V₋ x)

private local instance negativeH3NormedAddCommGroup : NormedAddCommGroup W₋ := inferInstance
private local instance negativeH3SeminormedAddCommGroup : SeminormedAddCommGroup W₋ :=
  (negativeH3NormedAddCommGroup s ρ a b ha hb).toSeminormedAddCommGroup

private local instance negativeH3BoundedSMul : IsBoundedSMul ℂ W₋ :=
  @NormedSpace.toIsBoundedSMul ℂ W₋ _
    (negativeH3SeminormedAddCommGroup s ρ a b ha hb)
    (HermitianSectionH3.originalNormedSpace (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb)

/-- Each fixed-output negative kernel row is continuous on an original completed H3 input. -/
theorem negativeDiracHeatKernel_row_H3_continuous {t : ℝ} (ht : 0 < t)
    (w : W₋) (x : M) :
    Continuous (fun y => negativeDiracHeatKernel s ρ a b ha hb t x y
      (negativeNativeH3Evaluation s ρ a b ha hb y w)) := by
  refine (negativeDiracEnergyModeSection_bound s ρ a b ha hb).elim ?_
  intro C hC
  refine (negativeNativeH3Evaluation_bound s ρ a b ha hb).elim ?_
  intro A hA
  exact IndexTheory.SpinCIndex.continuous_spectralSectionKernel_apply
    (negativeDiracEnergyModeSection s ρ a b ha hb)
    (negativeDiracEnergyRate s ρ a b ha hb)
    (negativeDiracEnergyRate_nonneg s ρ a b ha hb) C hC.1 2 hC.2
    (fun y => negativeNativeH3Evaluation s ρ a b ha hb y w)
    (A * ‖w‖) (mul_nonneg hA.1 (norm_nonneg w)) (fun y => hA.2 y w)
    (fun j => negativeNativeH3Evaluation_inner_continuous s ρ a b ha hb
      (negativeDiracEnergyModeH3 s ρ a b ha hb j) w)
    ht (negativeDiracHeat_summable s ρ a b ha hb (half_pos ht)) x

/-- A smooth input is evaluated literally in its original spinor fibers. -/
theorem negativeDiracHeatKernel_row_smooth_continuous {t : ℝ} (ht : 0 < t)
    (ψ : Spin4.NegativeSmoothL2 Cₛ s.metric) (x : M) :
    Continuous (fun y => negativeDiracHeatKernel s ρ a b ha hb t x y
      (HermitianSectionL2.toSection (F := Spin4.negativeSpinors) (V := V₋)
        I (riemannianVolumeMeasure I M s.metric) ψ y)) := by
  have h := negativeDiracHeatKernel_row_H3_continuous s ρ a b ha hb ht
    (HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.negativeSpinors) (V := V₋)
      I s.metric ρ a b ha hb ψ) x
  apply h.congr
  intro y
  exact congrArg (negativeDiracHeatKernel s ρ a b ha hb t x y)
    (negativeNativeH3Evaluation_smooth s ρ a b ha hb ψ y)

end Smoothability.SpinSpinCCompatibility
