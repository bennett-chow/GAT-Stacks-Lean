import Continuation.DiracHeatKernelAction.HermitianKernelAction
import Continuation.DiracHeatKernel.ActualPositiveKernel
import Continuation.DiracHeatH3.ActualPositiveHeat

/-! Integral representation of actual positive heat on original H3 and smooth inputs. -/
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

private theorem positiveResolvent_basis_rate (j : positiveDiracEnergyMode s ρ a b ha hb) :
    positiveDiracEnergyResolvent s ρ a b ha hb
      (positiveDiracEnergyEigenbasis s ρ a b ha hb j) =
    ((positiveDiracEnergyRate s ρ a b ha hb j + 1 : ℝ) : ℂ)⁻¹ •
      positiveDiracEnergyEigenbasis s ρ a b ha hb j :=
  (positiveDiracEnergyEigenbasis_apply s ρ a b ha hb j).trans
    (congrArg (fun z : ℂ => z • positiveDiracEnergyEigenbasis s ρ a b ha hb j)
      (positiveDiracEnergyRate_inv_add_one s ρ a b ha hb j).symm)

private theorem positiveSqLift_power :
    (HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb).comp (positiveDiracEnergyResolventSqH3 s ρ a b ha hb) =
    positiveDiracEnergyResolvent s ρ a b ha hb ^ 2 := by
  simpa only [pow_two, ContinuousLinearMap.mul_def] using
    positiveDiracEnergyResolventSqH3_inclusion s ρ a b ha hb

/-- The original positive spectral kernel acts by actual heat on every original H3 input.
The y-integral lies in the fixed original fiber over x. -/
theorem positiveDiracHeatKernel_apply_H3 {t : ℝ} (ht : 0 < t) (w : W₊) (x : M) :
    Integrable (fun y => positiveDiracHeatKernel s ρ a b ha hb t x y
      (positiveNativeH3Evaluation s ρ a b ha hb y w))
      (riemannianVolumeMeasure I M s.metric) ∧
    (∫ y, positiveDiracHeatKernel s ρ a b ha hb t x y
      (positiveNativeH3Evaluation s ρ a b ha hb y w)
      ∂riemannianVolumeMeasure I M s.metric) =
      positiveNativeH3Evaluation s ρ a b ha hb x
        (positiveDiracHeatH3 s ρ a b ha hb t ht
          (HermitianSectionH3.inclusion (F := Spin4.positiveSpinors) (V := V₊)
            I s.metric ρ a b ha hb w)) := by
  refine (positiveDiracEnergyModeSection_bound s ρ a b ha hb).elim ?_
  intro C hC
  exact HermitianH3Evaluation.integral_spectralKernel_apply_H3
    (F := Spin4.positiveSpinors) (V := V₊) I s.metric ρ a b ha hb (by simp)
    (positiveDiracEnergyEigenbasis s ρ a b ha hb)
    (positiveDiracEnergyRate s ρ a b ha hb)
    (positiveDiracEnergyRate_nonneg s ρ a b ha hb)
    (positiveDiracEnergyResolvent s ρ a b ha hb)
    (positiveResolvent_basis_rate s ρ a b ha hb)
    (positiveDonorH3Inclusion_injective s ρ a b ha hb)
    (positiveDiracEnergyResolventSqH3 s ρ a b ha hb) 2 (positiveSqLift_power s ρ a b ha hb)
    (positiveDiracEnergyModeH3 s ρ a b ha hb)
    (positiveDiracEnergyModeH3_inclusion s ρ a b ha hb) C hC.1 2 hC.2 ht
    (positiveDiracHeat_summable s ρ a b ha hb (half_pos ht)) w x

/-- On an original smooth input the integral uses its literal original section values. -/
theorem positiveDiracHeatKernel_apply_smooth {t : ℝ} (ht : 0 < t)
    (ψ : Spin4.PositiveSmoothL2 Cₛ s.metric) (x : M) :
    Integrable (fun y => positiveDiracHeatKernel s ρ a b ha hb t x y
      (HermitianSectionL2.toSection (F := Spin4.positiveSpinors) (V := V₊)
        I (riemannianVolumeMeasure I M s.metric) ψ y))
      (riemannianVolumeMeasure I M s.metric) ∧
    (∫ y, positiveDiracHeatKernel s ρ a b ha hb t x y
      (HermitianSectionL2.toSection (F := Spin4.positiveSpinors) (V := V₊)
        I (riemannianVolumeMeasure I M s.metric) ψ y)
      ∂riemannianVolumeMeasure I M s.metric) =
      positiveNativeH3Evaluation s ρ a b ha hb x
        (positiveDiracHeatH3 s ρ a b ha hb t ht
          (HermitianSectionL2.smoothEmbedding (F := Spin4.positiveSpinors) (V := V₊)
            I (riemannianVolumeMeasure I M s.metric) ψ)) := by
  have h := positiveDiracHeatKernel_apply_H3 s ρ a b ha hb ht
    (HermitianSectionH3.smoothEmbeddingH3 (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb ψ) x
  have he (y : M) := congrArg (positiveDiracHeatKernel s ρ a b ha hb t x y)
    (positiveNativeH3Evaluation_smooth s ρ a b ha hb ψ y)
  have heae := ae_of_all (riemannianVolumeMeasure I M s.metric) he
  refine ⟨h.1.congr heae, (integral_congr_ae heae).symm.trans (h.2.trans ?_)⟩
  exact congrArg (fun f : L₊ => positiveNativeH3Evaluation s ρ a b ha hb x
    (positiveDiracHeatH3 s ρ a b ha hb t ht f))
    (HermitianSectionH3.inclusion_smoothEmbedding (F := Spin4.positiveSpinors) (V := V₊)
      I s.metric ρ a b ha hb ψ)

end Smoothability.SpinSpinCCompatibility
