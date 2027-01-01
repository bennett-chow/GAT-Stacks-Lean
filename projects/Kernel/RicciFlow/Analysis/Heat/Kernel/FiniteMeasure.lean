/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Heat.Kernel.Positivity
import DifferentialGeometry.Analysis.Heat.Kernel.Representation
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# The constructed stationary heat kernel as a weakly continuous finite measure

At positive time this is the actual spectral heat kernel times Riemannian volume.
At nonpositive time it is extended by the Dirac measure. The extension serves only
to give a total time function; all density statements require positive time.
The endpoint laws below are derived from the constructed kernel approximation,
and are not assumptions on an abstract family of measures.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual stationary kernel measure, with its Dirac extension at nonpositive time. -/
def heatKernelFiniteMeasure (g : SmoothRiemannianMetric I M) (t : ℝ) (x : M) :
    FiniteMeasure M :=
  if ht : 0 < t then
    ⟨(riemannianVolumeMeasure (I := I) (M := M) g).withDensity
      (fun y => ENNReal.ofReal (heatKernel g t x y)),
      by
        let : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
          riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
        exact isFiniteMeasure_withDensity_ofReal
          ((heatKernel_right_contMDiff g ht x).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).2⟩
  else (diracProba x).toFiniteMeasure

/-- Positive-time kernel measure has precisely the constructed heat-kernel density. -/
theorem coe_heatKernelFiniteMeasure (g : SmoothRiemannianMetric I M)
    {t : ℝ} (ht : 0 < t) (x : M) :
    (heatKernelFiniteMeasure g t x : Measure M) =
      (riemannianVolumeMeasure (I := I) (M := M) g).withDensity
        (fun y => ENNReal.ofReal (heatKernel g t x y)) := by
  simp [heatKernelFiniteMeasure, ht]

/-- Integration against the actual kernel measure agrees with the heat-kernel integral. -/
theorem integral_heatKernelFiniteMeasure (g : SmoothRiemannianMetric I M)
    {t : ℝ} (ht : 0 < t) (x : M) (f : M → ℝ) :
    (∫ y, f y ∂(heatKernelFiniteMeasure g t x : Measure M)) =
      ∫ y, heatKernel g t x y * f y ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  rw [coe_heatKernelFiniteMeasure g ht x,
    integral_withDensity_eq_integral_toReal_smul
      (heatKernel_right_contMDiff g ht x).continuous.measurable.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (heatKernel_nonneg g ht x _), smul_eq_mul]

/-- Every completed kernel measure has total mass one, including its Dirac endpoint. -/
theorem isProbabilityMeasure_heatKernelFiniteMeasure (g : SmoothRiemannianMetric I M)
    (t : ℝ) (x : M) : IsProbabilityMeasure (heatKernelFiniteMeasure g t x : Measure M) := by
  by_cases ht : 0 < t
  · apply isProbabilityMeasure_iff_real.mpr
    have h := integral_heatKernelFiniteMeasure g ht x (fun _ => 1)
    simpa only [integral_const, smul_eq_mul, mul_one, integral_heatKernel g ht x] using h
  · simpa [heatKernelFiniteMeasure, ht] using
      (show IsProbabilityMeasure ((diracProba x).toFiniteMeasure : Measure M) from
        (inferInstance : IsProbabilityMeasure (Measure.dirac x)))

/-- Reversing time in the constructed kernel gives the genuine weak left endpoint. -/
theorem tendsto_heatKernelFiniteMeasure_left (g : SmoothRiemannianMetric I M)
    {a b : ℝ} (hab : a < b) (x : M) :
    Tendsto (fun r => heatKernelFiniteMeasure g (b-r) x) (𝓝[>] a)
      (𝓝 (heatKernelFiniteMeasure g (b-a) x)) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  rw [integral_heatKernelFiniteMeasure g (sub_pos.mpr hab)]
  have h := tendsto_integral_heatKernel_mul_time_dependent_left g hab
    (u := fun _ y => f y) (f.continuous.comp continuous_snd).continuousOn x
  apply h.congr'
  filter_upwards [(eventually_lt_nhds hab).filter_mono nhdsWithin_le_nhds] with r hr
  exact (integral_heatKernelFiniteMeasure g (sub_pos.mpr hr) x f).symm

/-- The constructed stationary kernel converges weakly to its pole at terminal time. -/
theorem tendsto_heatKernelFiniteMeasure_right (g : SmoothRiemannianMetric I M)
    (b : ℝ) (x : M) :
    Tendsto (fun r => heatKernelFiniteMeasure g (b-r) x) (𝓝[<] b)
      (𝓝 (diracProba x).toFiniteMeasure) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have h := tendsto_integral_heatKernel_mul_time_dependent_Icc g
    (a := b-1) (by linarith) (u := fun _ y => f y)
    (f.continuous.comp continuous_snd).continuousOn x
  have hf : (∫ y, f y ∂((diracProba x).toFiniteMeasure : Measure M)) = f x := by
    change (∫ y, f y ∂Measure.dirac x) = f x
    simp
  rw [hf]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (integral_heatKernelFiniteMeasure g (sub_pos.mpr hr) x f).symm

end DifferentialGeometry.Analysis.HeatEquation
