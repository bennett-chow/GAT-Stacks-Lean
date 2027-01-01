import Continuation.DiracHeatKernelTrace.ActualPositiveTrace
import Continuation.DiracHeatKernelTrace.ActualNegativeTrace
import Continuation.DiracHeatSupertrace.ActualIndex

/-! Integrated original spectral-fiber supertrace and the named Fredholm index. -/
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

private local instance negativeFiberFinite (x : M) : FiniteDimensional ℂ (V₋ x) :=
  VectorBundle.finiteDimensional ℂ Spin4.negativeSpinors V₋ x
local notation "L₋" => Spin4.NegativeL2Space Cₛ s.metric

/-- The integrable original diagonal fiber supertrace has the original positive
complex Fredholm index, with positive-minus-negative chiral sign. -/
theorem diracHeatKernel_integral_supertrace_eq_index {t : ℝ} (ht : 0 < t) :
    (∫ x, ((LinearMap.trace ℂ (V₊ x)
      (positiveDiracHeatKernel s ρ a b ha hb t x x).toLinearMap).re -
        (LinearMap.trace ℂ (V₋ x)
          (negativeDiracHeatKernel s ρ a b ha hb t x x).toLinearMap).re)
      ∂riemannianVolumeMeasure I M s.metric) =
        (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) := by
  let ep := positiveDiracEnergyEigenbasis s ρ a b ha hb
  let em := negativeDiracEnergyEigenbasis s ρ a b ha hb
  have hp := positiveDiracHeatKernel_integral_trace_eq_heat_diagonal s ρ a b ha hb ep ht
  have hm := negativeDiracHeatKernel_integral_trace_eq_heat_diagonal s ρ a b ha hb em ht
  have hi := congrArg Complex.re (diracHeat_supertrace_eq_index s ρ a b ha hb
    ep em t.toNNReal (Real.toNNReal_pos.mpr ht))
  rw [integral_sub (positiveDiracHeatKernel_trace_integrable s ρ a b ha hb ht)
    (negativeDiracHeatKernel_trace_integrable s ρ a b ha hb ht), hp, hm]
  simpa only [Complex.sub_re, Complex.intCast_re] using hi

end Smoothability.SpinSpinCCompatibility
