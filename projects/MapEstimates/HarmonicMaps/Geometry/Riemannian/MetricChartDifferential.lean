/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Metric.ChartLipschitz.DistanceComparison

/-!
# The differential in a frozen metric chart

The actual manifold differential is expressed in the isometric metric frame.
This identity is shared by immersion-distance and tangent-coordinate consumers.
No finite-dimensional parameter-space hypothesis is required.
-/

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Metric

variable {P E H M : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ P] in
theorem fderiv_metricChartEuclideanEquiv_comp_apply
    (g : SmoothRiemannianMetric I M) {f : P → M} {a : P}
    (hf : ContMDiffAt 𝓘(ℝ, P) I 1 f a) (v : P) :
    fderiv ℝ (fun x => metricChartEuclideanEquiv g (f a)
      (extChartAt I (f a) (f x))) a v =
        (metricEuclideanFrame g (f a)).symm (mfderiv 𝓘(ℝ, P) I f a v) := by
  let p := f a
  let e := trivializationAt E (TangentSpace I) p
  let A := metricChartEuclideanEquiv g p
  let C : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    fun q => A (extChartAt I p q)
  have hC : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 C p :=
    A.contDiff.contMDiff.contMDiffAt.comp p contMDiffAt_extChartAt
  have hd : fderiv ℝ (C ∘ f) a v =
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) C p
        (mfderiv 𝓘(ℝ, P) I f a v) := by
    have hc := mfderiv_comp_apply a (hC.mdifferentiableAt one_ne_zero)
      (hf.mdifferentiableAt one_ne_zero) v
    rw [mfderiv_eq_fderiv] at hc
    exact hc
  change fderiv ℝ (C ∘ f) a v = _
  rw [hd]
  rw [mfderiv_metricChartEuclideanEquiv_extChartAt g p p (mem_chart_source H p)]
  change metricChartEuclideanEquiv g p
    (e.continuousLinearMapAt ℝ p (mfderiv 𝓘(ℝ, P) I f a v)) = _
  rw [metricChartEuclideanEquiv, ContinuousLinearEquiv.trans_apply]
  congr 1
  rw [congrFun (e.symm_continuousLinearEquivAt_eq
    (R := ℝ) (FiberBundle.mem_baseSet_trivializationAt' p))
      (e.continuousLinearMapAt ℝ p (mfderiv 𝓘(ℝ, P) I f a v))]
  exact e.symmL_continuousLinearMapAt (FiberBundle.mem_baseSet_trivializationAt' p) _

end DifferentialGeometry.Geometry.Metric
end
