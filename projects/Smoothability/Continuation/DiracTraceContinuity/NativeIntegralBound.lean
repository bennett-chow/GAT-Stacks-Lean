import Continuation.DiracTraceContinuity.IntegralRemainder
import Continuation.DiracTraceContinuity.NativeIntegrability
import Continuation.DiracHeatKernelTrace.ActualPositiveTrace
import Continuation.DiracHeatKernelTrace.ActualNegativeTrace
import Continuation.SpinCCompatibility.VolumeCompatibility
import Continuation.DiracHeatKernelTrace.KernelTraceIntegrability
import Continuation.DiracHeatKernel.ActualPositiveKernel
import Continuation.DiracHeatTrace.ActualPositiveTrace

/-! Integrated remainder for the actual diagonal chiral kernel traces. -/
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
  (N : ℕ) {t : ℝ} (ht : 0 < t) (C : ℝ)
include ht

/-- The original positive diagonal trace remainder integrates against the unchanged metric
volume, with exactly its total volume as factor. -/
theorem norm_integral_positiveDiracHeatKernel_sub_polynomial_le
    (hA : ∀ k ∈ Finset.range (N + 1),
      Integrable (fun x => positiveGaussianTraceCoefficient s B x k) s.metricVolume)
    (h : ∀ x : M,
      ‖LinearMap.trace ℂ (V₊ x) (positiveDiracHeatKernel s ρ a b ha hb t x x).toLinearMap -
        (((4 * Real.pi * t) ^ (-2 : ℝ) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range (N + 1), (t ^ k : ℝ) • positiveGaussianTraceCoefficient s B x k‖ ≤ C) :
    ‖(∫ x, (LinearMap.trace ℂ (V₊ x)
        (positiveDiracHeatKernel s ρ a b ha hb t x x).toLinearMap).re ∂s.metricVolume) -
      (4 * Real.pi * t) ^ (-2 : ℝ) * ∑ k ∈ Finset.range (N + 1),
        t ^ k * ∫ x, (positiveGaussianTraceCoefficient s B x k).re ∂s.metricVolume‖ ≤
          C * (s.metricVolume univ).toReal := by
  have hμ : s.metricVolume = riemannianVolumeMeasure I M s.metric :=
    (donorVolume_eq_accepted s.metric).symm
  have hH := positiveDiracHeatKernel_trace_integrable s ρ a b ha hb ht
  rw [← hμ] at hH
  have hr (x : M) :
      ‖(LinearMap.trace ℂ (V₊ x)
          (positiveDiracHeatKernel s ρ a b ha hb t x x).toLinearMap).re -
        ∑ k ∈ Finset.range (N + 1),
          ((4 * Real.pi * t) ^ (-2 : ℝ) * t ^ k) •
            (positiveGaussianTraceCoefficient s B x k).re‖ ≤ C := by
    have hx := (Complex.abs_re_le_norm
      (LinearMap.trace ℂ (V₊ x)
        (positiveDiracHeatKernel s ρ a b ha hb t x x).toLinearMap -
        (((4 * Real.pi * t) ^ (-2 : ℝ) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range (N + 1), (t ^ k : ℝ) •
            positiveGaussianTraceCoefficient s B x k)).trans (h x)
    simpa only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.re_sum, Complex.smul_re, smul_eq_mul,
      Finset.mul_sum, mul_assoc, Real.norm_eq_abs] using hx
  have hbnd := norm_integral_sub_finsetSum_smul_le s.metricVolume (Finset.range (N + 1))
    (fun k => (4 * Real.pi * t) ^ (-2 : ℝ) * t ^ k)
    (fun k x => (positiveGaussianTraceCoefficient s B x k).re)
    (fun x => (LinearMap.trace ℂ (V₊ x)
      (positiveDiracHeatKernel s ρ a b ha hb t x x).toLinearMap).re) C
    (fun k hk => (hA k hk).re) hH (Filter.Eventually.of_forall hr)
  simpa only [smul_eq_mul, Finset.mul_sum, mul_assoc, Measure.real] using hbnd

/-- The original negative diagonal trace remainder integrates against the unchanged metric
volume, with exactly its total volume as factor. -/
theorem norm_integral_negativeDiracHeatKernel_sub_polynomial_le
    (hA : ∀ k ∈ Finset.range (N + 1),
      Integrable (fun x => negativeGaussianTraceCoefficient s B x k) s.metricVolume)
    (h : ∀ x : M,
      ‖LinearMap.trace ℂ (V₋ x) (negativeDiracHeatKernel s ρ a b ha hb t x x).toLinearMap -
        (((4 * Real.pi * t) ^ (-2 : ℝ) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range (N + 1), (t ^ k : ℝ) • negativeGaussianTraceCoefficient s B x k‖ ≤ C) :
    ‖(∫ x, (LinearMap.trace ℂ (V₋ x)
        (negativeDiracHeatKernel s ρ a b ha hb t x x).toLinearMap).re ∂s.metricVolume) -
      (4 * Real.pi * t) ^ (-2 : ℝ) * ∑ k ∈ Finset.range (N + 1),
        t ^ k * ∫ x, (negativeGaussianTraceCoefficient s B x k).re ∂s.metricVolume‖ ≤
          C * (s.metricVolume univ).toReal := by
  have hμ : s.metricVolume = riemannianVolumeMeasure I M s.metric :=
    (donorVolume_eq_accepted s.metric).symm
  have hH := negativeDiracHeatKernel_trace_integrable s ρ a b ha hb ht
  rw [← hμ] at hH
  have hr (x : M) :
      ‖(LinearMap.trace ℂ (V₋ x)
          (negativeDiracHeatKernel s ρ a b ha hb t x x).toLinearMap).re -
        ∑ k ∈ Finset.range (N + 1),
          ((4 * Real.pi * t) ^ (-2 : ℝ) * t ^ k) •
            (negativeGaussianTraceCoefficient s B x k).re‖ ≤ C := by
    have hx := (Complex.abs_re_le_norm
      (LinearMap.trace ℂ (V₋ x)
        (negativeDiracHeatKernel s ρ a b ha hb t x x).toLinearMap -
        (((4 * Real.pi * t) ^ (-2 : ℝ) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range (N + 1), (t ^ k : ℝ) •
            negativeGaussianTraceCoefficient s B x k)).trans (h x)
    simpa only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.re_sum, Complex.smul_re, smul_eq_mul,
      Finset.mul_sum, mul_assoc, Real.norm_eq_abs] using hx
  have hbnd := norm_integral_sub_finsetSum_smul_le s.metricVolume (Finset.range (N + 1))
    (fun k => (4 * Real.pi * t) ^ (-2 : ℝ) * t ^ k)
    (fun k x => (negativeGaussianTraceCoefficient s B x k).re)
    (fun x => (LinearMap.trace ℂ (V₋ x)
      (negativeDiracHeatKernel s ρ a b ha hb t x x).toLinearMap).re) C
    (fun k hk => (hA k hk).re) hH (Filter.Eventually.of_forall hr)
  simpa only [smul_eq_mul, Finset.mul_sum, mul_assoc, Measure.real] using hbnd

end Smoothability.SpinSpinCCompatibility
