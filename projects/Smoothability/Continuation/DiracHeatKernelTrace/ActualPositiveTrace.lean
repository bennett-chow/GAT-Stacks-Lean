import Continuation.DiracHeatKernelTrace.KernelTraceIntegrability
import Continuation.DiracHeatKernel.ActualPositiveKernel
import Continuation.DiracHeatTrace.ActualPositiveTrace

/-! Integrable diagonal trace of the actual positive spectral kernel. -/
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

private local instance positiveFiberFinite (x : M) : FiniteDimensional ℂ (V₊ x) :=
  VectorBundle.finiteDimensional ℂ Spin4.positiveSpinors V₊ x
private local instance nativeKernelVolumeFinite :
    IsFiniteMeasure (riemannianVolumeMeasure I M s.metric) := Spin4.volumeFinite s.metric

local notation "L₊" => Spin4.PositiveL2Space Cₛ s.metric

/-- Ordinary complex fiber trace of the original diagonal kernel has its genuine mode sum. -/
theorem positiveDiracHeatKernel_trace_hasSum {t : ℝ} (ht : 0 < t) (x : M) :
    HasSum (fun j : positiveDiracEnergyMode s ρ a b ha hb =>
      ((Real.exp (-t * positiveDiracEnergyRate s ρ a b ha hb j) *
        ‖positiveDiracEnergyModeSection s ρ a b ha hb j x‖ ^ 2 : ℝ) : ℂ))
      (LinearMap.trace ℂ (V₊ x) (positiveDiracHeatKernel s ρ a b ha hb t x x).toLinearMap) := by
  refine (positiveDiracEnergyModeSection_bound s ρ a b ha hb).elim ?_
  intro C hC
  exact IndexTheory.SpinCIndex.spectralSectionKernel_trace_hasSum
    (positiveDiracEnergyModeSection s ρ a b ha hb)
    (positiveDiracEnergyRate s ρ a b ha hb)
    (positiveDiracEnergyRate_nonneg s ρ a b ha hb) C hC.1 2 hC.2 ht
    (positiveDiracHeat_summable s ρ a b ha hb (half_pos ht)) x

/-- The real part of the original complex diagonal fiber trace is integrable. -/
theorem positiveDiracHeatKernel_trace_integrable {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => (LinearMap.trace ℂ (V₊ x)
      (positiveDiracHeatKernel s ρ a b ha hb t x x).toLinearMap).re)
      (riemannianVolumeMeasure I M s.metric) := by
  refine (positiveDiracEnergyModeSection_bound s ρ a b ha hb).elim ?_
  intro C hC
  exact IndexTheory.SpinCIndex.integrable_re_trace_spectralSectionKernel
    (riemannianVolumeMeasure I M s.metric)
    (positiveDiracEnergyModeSection s ρ a b ha hb)
    (positiveDiracEnergyRate s ρ a b ha hb)
    (positiveDiracEnergyRate_nonneg s ρ a b ha hb) C hC.1 2 hC.2
    (fun j => (positiveDiracEnergyModeSection_integral_norm s ρ a b ha hb j).1) ht
    (positiveDiracHeat_summable s ρ a b ha hb (half_pos ht))

/-- Integration uses the unchanged Riemannian volume and original complex normalization. -/
theorem positiveDiracHeatKernel_integral_trace {t : ℝ} (ht : 0 < t) :
    (∫ x, (LinearMap.trace ℂ (V₊ x)
      (positiveDiracHeatKernel s ρ a b ha hb t x x).toLinearMap).re
        ∂riemannianVolumeMeasure I M s.metric) =
      ∑' j : positiveDiracEnergyMode s ρ a b ha hb,
        Real.exp (-t * positiveDiracEnergyRate s ρ a b ha hb j) := by
  refine (positiveDiracEnergyModeSection_bound s ρ a b ha hb).elim ?_
  intro C hC
  exact IndexTheory.SpinCIndex.integral_re_trace_spectralSectionKernel
    (riemannianVolumeMeasure I M s.metric)
    (positiveDiracEnergyModeSection s ρ a b ha hb)
    (positiveDiracEnergyRate s ρ a b ha hb)
    (positiveDiracEnergyRate_nonneg s ρ a b ha hb) C hC.1 2 hC.2
    (fun j => (positiveDiracEnergyModeSection_integral_norm s ρ a b ha hb j).1)
    (fun j => (positiveDiracEnergyModeSection_integral_norm s ρ a b ha hb j).2) ht
    (positiveDiracHeat_summable s ρ a b ha hb (half_pos ht))

/-- The integrated diagonal fiber trace equals the actual heat trace in any original L2 basis. -/
theorem positiveDiracHeatKernel_integral_trace_eq_heat_diagonal
    {κ : Type*} (e : HilbertBasis κ ℂ L₊) {t : ℝ} (ht : 0 < t) :
    (∫ x, (LinearMap.trace ℂ (V₊ x)
      (positiveDiracHeatKernel s ρ a b ha hb t x x).toLinearMap).re
        ∂riemannianVolumeMeasure I M s.metric) =
      (∑' j, inner ℂ (e j) (positiveDiracHeat s ρ a b ha hb t.toNNReal (e j))).re := by
  have hd := congrArg Complex.re
    (positiveDiracHeat_hasSum_diagonal s ρ a b ha hb e t.toNNReal
      (Real.toNNReal_pos.mpr ht)).tsum_eq
  simp only [Complex.ofReal_re, Real.coe_toNNReal t ht.le] at hd
  refine (positiveDiracHeatKernel_integral_trace s ρ a b ha hb ht).trans ?_
  refine (tsum_congr ?_).trans hd.symm
  intro j
  congr 1
  ring

end Smoothability.SpinSpinCCompatibility
