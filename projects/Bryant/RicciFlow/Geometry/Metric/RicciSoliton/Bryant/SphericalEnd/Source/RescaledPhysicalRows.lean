/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalRegularSlabs
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NestedPhysicalIsometry
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RescaledKernelMeasure

/-! # Genuine physical distances and conjugate measures in final blow-up units

The coordinates onto the closed manifold simultaneously identify distances,
transition kernels and distinguished second-pole probabilities with the
normalized smooth metric and its normalized fundamental solution.
-/

noncomputable section
open Set MeasureTheory Bamler Manifold DifferentialGeometry Function ProbabilityTheory
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped ContDiff Manifold ENNReal NNReal
universe u
namespace BryantBlueprint
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩

/-- Physical-coordinate identification of every transition row on a regular slab,
including the identity kernel at equal times. -/
theorem map_kernel_to_conjugate (S : ClosedFlowSource.{u}) (a b : Ico 0 S.endTime)
    {K : KernelFunction S.Space} (hK : IsEvolvingHeatKernel S.solution.family.metric a b K)
    (s t : Ico 0 S.endTime) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (x : S.flow.Slice t) :
    ((S.flow.kernel s t hst x).map (S.coords s).symm) =
      conjugateKernelMeasure S.solution.family.metric K t ((S.coords t).symm x) s := by
  rcases hst.lt_or_eq with h | rfl
  · have hh := congrArg ProbabilityMeasure.toMeasure
      (S.transitionProbabilityIn_eq_conjugateKernelProbability a b hK s t has h htb
        ((S.coords t).symm x))
    change ((S.flow.kernel s t h.le ((S.coords t) ((S.coords t).symm x))).map (S.coords s).symm) =
      _ at hh
    simpa only [Homeomorph.apply_symm_apply, coe_conjugateKernelProbability] using hh
  · rw [S.flow.kernel_refl, Kernel.id_apply, conjugateKernelMeasure_self,
      Measure.map_dirac' (S.coords s).symm.continuous.measurable]

namespace PhysicalTangentSequence
open MetricFlow
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
attribute [local instance] scale_ne secondScale_ne

/-- Original time of each measured slice in the normalized coordinates. -/
theorem coe_physicalSliceTime (R : PhysicalTangentSequence S Q) (n : ℕ)
    (v : (R.approximant n).times) :
    (R.physicalSliceTime n v : ℝ) = (R.physicalPoleTime n : ℝ) + (v : ℝ) / R.metricDilation n := by
  rw [R.coe_physicalPoleTime]
  exact S.flow.nested_physical_time (R.time n) (R.pole n) (R.scale n)
    ⟨R.secondTime, R.actual n⟩ (R.secondPole n) (R.secondScale n) v

/-- These are the intrinsic distances of the normalized smooth source tensor. -/
theorem edist_eq_physicalMetricFamily (R : PhysicalTangentSequence S Q) (n : ℕ)
    (v : (R.approximant n).times) (x y : (R.approximant n).flow.Slice v) :
    edist x y = riemannianEDistOf (R.physicalMetricFamily n v)
      (R.physicalCoordinate n v x) (R.physicalCoordinate n v y) := by
  let θ := R.physicalSliceTime n v
  let proj := S.flow.nestedPhysicalPoint (R.time n) (R.pole n) (R.scale n)
    ⟨R.secondTime, R.actual n⟩ (R.secondPole n) (R.secondScale n) v
  have hh := S.presentation.distance θ ((S.coords θ).symm (proj x)) ((S.coords θ).symm (proj y))
  simp only [Homeomorph.apply_symm_apply] at hh
  change edist x y = riemannianEDistOf (scaleMetric (R.metricDilation n)
    (R.metricDilation_pos n) (S.solution.family.metric _)) ((S.coords θ).symm (proj x))
      ((S.coords θ).symm (proj y))
  rw [edistOf_scale, ← R.coe_physicalSliceTime, metricDilation,
    Real.sqrt_sq (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)),
    ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  change _ = _ * _ * riemannianEDistOf (S.solution.base.metric θ) _ _
  rw [← hh]
  exact S.flow.nested_physical_edist _ _ _ _ _ _ v x y

/-- The physical coordinate covers the entire closed source in each slice. -/
theorem surjective_physicalCoordinate (R : PhysicalTangentSequence S Q) (n : ℕ)
    (v : (R.approximant n).times) : Surjective (R.physicalCoordinate n v) :=
  (S.coords (R.physicalSliceTime n v)).symm.surjective.comp (R.surjective_nestedPhysicalPoint n v)

/-- The distinguished measure equals the *rescaled* physical kernel with pole
at normalized time zero, for every original fundamental solution on the slab. -/
theorem map_probability_rescaled_kernel (R : PhysicalTangentSequence S Q) (n : ℕ)
    (v : (R.approximant n).times) (a : Ico 0 S.endTime) {K : KernelFunction S.Space}
    (hK : IsEvolvingHeatKernel S.solution.family.metric a (R.physicalPoleTime n) K)
    (ha : a ≤ R.physicalSliceTime n v) :
    ((R.approximant n).conjugate.probability v).toMeasure.map (R.physicalCoordinate n v) =
      conjugateKernelMeasure (R.physicalMetricFamily n)
        (rescaledKernel (Module.finrank ℝ (Euc 4)) K (R.metricDilation n) (R.physicalPoleTime n))
        0 ((S.coords (R.physicalPoleTime n)).symm (R.physicalPole n)) v := by
  have hneg : (v : ℝ) ≤ 0 := by
    have h := R.physicalSliceTime_lt_pole n v
    change (R.physicalSliceTime n v : ℝ) < (R.physicalPoleTime n : ℝ) at h
    rw [R.coe_physicalSliceTime] at h
    by_contra! hv
    linarith [div_nonneg hv.le (R.metricDilation_pos n).le]
  rw [conjugateKernelMeasure_rescaled _ _ _ _ _ _ _ hneg, zero_div, add_zero,
    ← R.coe_physicalSliceTime]
  exact R.map_probability_eq_fundamental n v a hK ha

/-- All transition measures, including the equal-time identity row, agree
with the normalized physical conjugate kernel in smooth coordinates. -/
theorem map_kernel_rescaled_kernel (R : PhysicalTangentSequence S Q) (n : ℕ)
    {v w : (R.approximant n).times} (h : v ≤ w) (x : (R.approximant n).flow.Slice w)
    (a : Ico 0 S.endTime) {K : KernelFunction S.Space}
    (hK : IsEvolvingHeatKernel S.solution.family.metric a (R.physicalPoleTime n) K)
    (ha : a ≤ R.physicalSliceTime n v) :
    ((R.approximant n).flow.kernel v w h x).map (R.physicalCoordinate n v) =
      conjugateKernelMeasure (R.physicalMetricFamily n)
        (rescaledKernel (Module.finrank ℝ (Euc 4)) K (R.metricDilation n) (R.physicalPoleTime n))
        w (R.physicalCoordinate n w x) v := by
  rw [conjugateKernelMeasure_rescaled _ _ _ _ _ _ _ h, ← R.coe_physicalSliceTime,
    ← R.coe_physicalSliceTime]
  let θ := R.physicalSliceTime n v
  let η := R.physicalSliceTime n w
  let proj := S.flow.nestedPhysicalPoint (R.time n) (R.pole n) (R.scale n)
    ⟨R.secondTime, R.actual n⟩ (R.secondPole n) (R.secondScale n) v
  have hp : Measurable (proj : (R.approximant n).flow.Slice v → S.flow.Slice θ) :=
    (S.flow.measurable_pointedPhysicalPoint _ _ _ _).comp
      ((S.flow.rescaledPointedPair (R.time n) (R.pole n) (R.scale n)).flow
        |>.measurable_pointedPhysicalPoint _ _ _ _)
  have hmap := Measure.map_map (μ := (R.approximant n).flow.kernel v w h x)
    (S.coords θ).symm.continuous.measurable hp
  have hrow := S.flow.nested_physical_kernel (R.time n) (R.pole n) (R.scale n)
    ⟨R.secondTime, R.actual n⟩ (R.secondPole n) (R.secondScale n) h x
  exact hmap.symm.trans ((congrArg (Measure.map (S.coords θ).symm) hrow).trans
    (map_kernel_to_conjugate S a (R.physicalPoleTime n) hK θ η ha _
      (R.physicalSliceTime_lt_pole n w).le _))

end PhysicalTangentSequence
end BryantBlueprint
