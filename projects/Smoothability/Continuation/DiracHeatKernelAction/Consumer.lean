import Continuation.DiracHeatKernelAction.All

/-! Actual integrated-kernel action recovers the original heat L2 norm. -/
noncomputable section
open Bundle Set MeasureTheory IndexTheory.Index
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

local notation "L₊" => Spin4.PositiveL2Space Cₛ s.metric

local notation "L₋" => Spin4.NegativeL2Space Cₛ s.metric
private local instance negativeFiberComplete (x : M) : CompleteSpace (V₋ x) := by
  let : FiniteDimensional ℂ (V₋ x) := VectorBundle.finiteDimensional ℂ Spin4.negativeSpinors V₋ x
  exact FiniteDimensional.complete ℂ (V₋ x)

/-- Integrating the genuine kernel gives exactly the original heat L2 norm. -/
example {t : ℝ} (ht : 0 < t) (w : W₊) :
    Integrable (fun x => ‖∫ y, positiveDiracHeatKernel s ρ a b ha hb t x y
      (positiveNativeH3Evaluation s ρ a b ha hb y w)
      ∂riemannianVolumeMeasure I M s.metric‖ ^ 2)
      (riemannianVolumeMeasure I M s.metric) ∧
    (∫ x, ‖∫ y, positiveDiracHeatKernel s ρ a b ha hb t x y
      (positiveNativeH3Evaluation s ρ a b ha hb y w)
      ∂riemannianVolumeMeasure I M s.metric‖ ^ 2
      ∂riemannianVolumeMeasure I M s.metric) =
      ‖positiveDiracHeat s ρ a b ha hb t.toNNReal
        (HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
          I s.metric ρ a b ha hb w)‖ ^ 2 := by
  let f := HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
    I s.metric ρ a b ha hb w
  have h := positiveNativeH3Evaluation_integral_norm s ρ a b ha hb
    (positiveDiracHeatH3 s ρ a b ha hb t ht f)
  have he (x : M) := congrArg (fun z : V₊ x => ‖z‖ ^ 2)
    (positiveDiracHeatKernel_apply_H3 s ρ a b ha hb ht w x).2
  have heae := ae_of_all (riemannianVolumeMeasure I M s.metric) he
  refine ⟨h.1.congr (Filter.EventuallyEq.symm heae), (integral_congr_ae heae).trans (h.2.trans ?_)⟩
  exact congrArg (fun z : L₊ => ‖z‖ ^ 2)
    (DFunLike.congr_fun (positiveDiracHeatH3_inclusion s ρ a b ha hb t ht) f)

/-- Integrating the genuine kernel gives exactly the original heat L2 norm. -/
example {t : ℝ} (ht : 0 < t) (w : W₋) :
    Integrable (fun x => ‖∫ y, negativeDiracHeatKernel s ρ a b ha hb t x y
      (negativeNativeH3Evaluation s ρ a b ha hb y w)
      ∂riemannianVolumeMeasure I M s.metric‖ ^ 2)
      (riemannianVolumeMeasure I M s.metric) ∧
    (∫ x, ‖∫ y, negativeDiracHeatKernel s ρ a b ha hb t x y
      (negativeNativeH3Evaluation s ρ a b ha hb y w)
      ∂riemannianVolumeMeasure I M s.metric‖ ^ 2
      ∂riemannianVolumeMeasure I M s.metric) =
      ‖negativeDiracHeat s ρ a b ha hb t.toNNReal
        (HermitianSectionH3.inclusion (F := Spin4.negativeSpinors) (V := V₋)
          I s.metric ρ a b ha hb w)‖ ^ 2 := by
  let f := HermitianSectionH3.inclusion (F := Spin4.negativeSpinors) (V := V₋)
    I s.metric ρ a b ha hb w
  have h := negativeNativeH3Evaluation_integral_norm s ρ a b ha hb
    (negativeDiracHeatH3 s ρ a b ha hb t ht f)
  have he (x : M) := congrArg (fun z : V₋ x => ‖z‖ ^ 2)
    (negativeDiracHeatKernel_apply_H3 s ρ a b ha hb ht w x).2
  have heae := ae_of_all (riemannianVolumeMeasure I M s.metric) he
  refine ⟨h.1.congr (Filter.EventuallyEq.symm heae), (integral_congr_ae heae).trans (h.2.trans ?_)⟩
  exact congrArg (fun z : L₋ => ‖z‖ ^ 2)
    (DFunLike.congr_fun (negativeDiracHeatH3_inclusion s ρ a b ha hb t ht) f)

end Smoothability.SpinSpinCCompatibility
