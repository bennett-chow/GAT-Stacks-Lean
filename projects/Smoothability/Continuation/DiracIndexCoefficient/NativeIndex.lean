import Continuation.DiracIndexCoefficient.GaussianCoefficient
import Continuation.DiracHeatKernelTrace.ActualIndex
import Continuation.DiracTraceContinuity.IntegralRemainder
import Continuation.DiracTraceContinuity.NativeIntegrability
import Continuation.DiracHeatKernelTrace.ActualPositiveTrace
import Continuation.DiracHeatKernelTrace.ActualNegativeTrace
import Continuation.SpinCCompatibility.VolumeCompatibility
import Continuation.DiracHeatKernelTrace.KernelTraceIntegrability
import Continuation.DiracHeatKernel.ActualPositiveKernel
import Continuation.DiracHeatTrace.ActualPositiveTrace

/-! The original Fredholm index as the integrated second original Gaussian coefficient. -/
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

local notation "S" => Fin 4 → ℂ
private local instance fullSpinorNorm (z : M) : NormedAddCommGroup (s.spinorCore.Fiber z) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance fullSpinorComplexSpace (z : M) : NormedSpace ℂ (s.spinorCore.Fiber z) :=
  inferInstanceAs (NormedSpace ℂ S)
variable (B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
  (N : ℕ) (Cp Cn : ℝ)

/-- Actual integrated Gaussian remainders determine the original Fredholm index and the
first two integrated supertrace coefficients, with the original positive-minus-negative sign. -/
theorem diracIndex_coefficients_of_integratedGaussianRemainder
    (hA : ∀ k ∈ Finset.range (N + 3),
      Integrable (fun x => positiveGaussianTraceCoefficient s B x k) s.metricVolume ∧
      Integrable (fun x => negativeGaussianTraceCoefficient s B x k) s.metricVolume)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖(∫ x, (LinearMap.trace ℂ (V₊ x)
          (positiveDiracHeatKernel s ρ a b ha hb t x x).toLinearMap).re ∂s.metricVolume) -
        (4 * Real.pi * t) ^ (-2 : ℝ) * ∑ k ∈ Finset.range (N + 3),
          t ^ k * ∫ x, (positiveGaussianTraceCoefficient s B x k).re ∂s.metricVolume‖ ≤
            Cp * t ∧
      ‖(∫ x, (LinearMap.trace ℂ (V₋ x)
          (negativeDiracHeatKernel s ρ a b ha hb t x x).toLinearMap).re ∂s.metricVolume) -
        (4 * Real.pi * t) ^ (-2 : ℝ) * ∑ k ∈ Finset.range (N + 3),
          t ^ k * ∫ x, (negativeGaussianTraceCoefficient s B x k).re ∂s.metricVolume‖ ≤
            Cn * t) :
    (∫ x, ((positiveGaussianTraceCoefficient s B x 0).re -
      (negativeGaussianTraceCoefficient s B x 0).re) ∂s.metricVolume) = 0 ∧
    (∫ x, ((positiveGaussianTraceCoefficient s B x 1).re -
      (negativeGaussianTraceCoefficient s B x 1).re) ∂s.metricVolume) = 0 ∧
    (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) =
      (4 * Real.pi) ^ (-2 : ℝ) *
        ∫ x, ((positiveGaussianTraceCoefficient s B x 2).re -
          (negativeGaussianTraceCoefficient s B x 2).re) ∂s.metricVolume := by
  let Ap : ℕ → ℝ := fun k => ∫ x,
    (positiveGaussianTraceCoefficient s B x k).re ∂s.metricVolume
  let An : ℕ → ℝ := fun k => ∫ x,
    (negativeGaussianTraceCoefficient s B x k).re ∂s.metricVolume
  let A : ℕ → ℝ := fun k => Ap k - An k
  let v : ℝ := s.positiveSpinorH1Dirac.toLinearMap.index
  have hμ : s.metricVolume = riemannianVolumeMeasure I M s.metric :=
    (donorVolume_eq_accepted s.metric).symm
  have hdiff (t : ℝ) (ht : 0 < t) :
      v = (∫ x, (LinearMap.trace ℂ (V₊ x)
        (positiveDiracHeatKernel s ρ a b ha hb t x x).toLinearMap).re ∂s.metricVolume) -
      (∫ x, (LinearMap.trace ℂ (V₋ x)
        (negativeDiracHeatKernel s ρ a b ha hb t x x).toLinearMap).re ∂s.metricVolume) := by
    rw [hμ]
    exact (diracHeatKernel_integral_supertrace_eq_index s ρ a b ha hb ht).symm.trans
      (integral_sub (positiveDiracHeatKernel_trace_integrable s ρ a b ha hb ht)
        (negativeDiracHeatKernel_trace_integrable s ρ a b ha hb ht))
  have hbnd (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
      ‖v - (4 * Real.pi * t) ^ (-2 : ℝ) *
        ∑ k ∈ Finset.range (N + 3), t ^ k * A k‖ ≤ (Cp + Cn) * t := by
    let Hp := ∫ x, (LinearMap.trace ℂ (V₊ x)
      (positiveDiracHeatKernel s ρ a b ha hb t x x).toLinearMap).re ∂s.metricVolume
    let Hn := ∫ x, (LinearMap.trace ℂ (V₋ x)
      (negativeDiracHeatKernel s ρ a b ha hb t x x).toLinearMap).re ∂s.metricVolume
    let g : ℝ := (4 * Real.pi * t) ^ (-2 : ℝ)
    have he : v - g * ∑ k ∈ Finset.range (N + 3), t ^ k * A k =
        (Hp - g * ∑ k ∈ Finset.range (N + 3), t ^ k * Ap k) -
          (Hn - g * ∑ k ∈ Finset.range (N + 3), t ^ k * An k) := by
      rw [hdiff t ht]
      simp only [A, mul_sub, Finset.sum_sub_distrib]
      dsimp only [Hp, Hn]
      ring
    rw [he]
    exact (norm_sub_le _ _).trans ((add_le_add (h t ht ht1).1 (h t ht ht1).2).trans_eq
      (by ring))
  have hcoeff := GaussianFourier.constant_gaussian4_coefficients_of_linear_remainder
    A N v (Cp + Cn) hbnd
  have hint (k : ℕ) (hk : k ∈ Finset.range (N + 3)) :
      (∫ x, ((positiveGaussianTraceCoefficient s B x k).re -
        (negativeGaussianTraceCoefficient s B x k).re) ∂s.metricVolume) = A k :=
    integral_sub (hA k hk).1.re (hA k hk).2.re
  rw [hint 0 (by simp), hint 1 (by simp), hint 2 (by simp)]
  exact hcoeff

end Smoothability.SpinSpinCCompatibility
