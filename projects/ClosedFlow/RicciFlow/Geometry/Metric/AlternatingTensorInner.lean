/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricCongr
import DifferentialGeometry.Geometry.Metric.MetricFiberData.Topology
import DifferentialGeometry.Geometry.Metric.ExteriorPower

/-! # Raw and exterior inner products of alternating tensors -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

universe uE uH uM

namespace DifferentialGeometry.Tensor0SBundle

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

-- a and b, the original fiber CLE inverse, and both original raw tensors
-- are bound BEFORE installing the actual g-metric tangent norm.
-- OfTopology retains the original topology, so a and b themselves are reused.
/-- The raw covariant tensor pairing is the factorial multiple of the exterior pairing,
for arbitrary alternating elements in the original fiber topology. -/
theorem inner0S_alternating_eq_factorial_mul_exterior_inner
    (g : SmoothRiemannianMetric I M) (x : M) (l : ℕ)
    (a b : (TangentSpace I x) [⋀^Fin l]→L[ℝ] ℝ) :
    let toTensor := (tensor0SSpaceFiberContinuousLinearEquiv (I := I) l x).symm
    let A : Tensor0SSpace l I x := toTensor a.toContinuousMultilinearMap
    let B : Tensor0SSpace l I x := toTensor b.toContinuousMultilinearMap
    let DT := (tangentMetricData (I := I) g x).metric
    letI : NormedAddCommGroup (TangentSpace I x) :=
      DT.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ (TangentSpace I x) :=
      DT.toInnerProductSpaceOfTopology
    inner0S g x l A B = (l.factorial : ℝ) *
      inner ℝ ((exteriorPower.musicalEquiv l).symm a)
        ((exteriorPower.musicalEquiv l).symm b)
 := by
  classical
  let toTensor := (tensor0SSpaceFiberContinuousLinearEquiv (I := I) l x).symm
  let A : Tensor0SSpace l I x := toTensor a.toContinuousMultilinearMap
  let B : Tensor0SSpace l I x := toTensor b.toContinuousMultilinearMap
  let DT := (tangentMetricData (I := I) g x).metric
  let : NormedAddCommGroup (TangentSpace I x) := DT.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) := DT.toInnerProductSpaceOfTopology
  change inner0S g x l A B = (l.factorial : ℝ) *
    inner ℝ ((exteriorPower.musicalEquiv l).symm a)
      ((exteriorPower.musicalEquiv l).symm b)
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have horth : ∀ i j, g.inner x (e.toBasis i) (e.toBasis j) =
      if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [← TangentMetricData.inner_eq (tangentMetricData (I := I) g x)]
    change inner ℝ (e i) (e j) = _
    exact e.inner_eq_ite i j
  rw [inner0S_identity_eq_sum g x l e.toBasis
    (metricInverseInBasis_identity_of_orthonormal g e.toBasis horth)]
  change (∑ j : Fin l → Fin (Module.finrank ℝ (TangentSpace I x)),
    a (fun i => e (j i)) * b (fun i => e (j i))) = _
  exact exteriorPower.sum_mul_eq_factorial_mul_inner l e a b

end DifferentialGeometry.Tensor0SBundle
