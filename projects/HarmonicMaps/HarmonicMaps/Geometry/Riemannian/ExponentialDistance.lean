/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Exponential.RadialPath
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Bundle.FiberBundleHausdorff


/-! # Distance bound for an actual exponential vector -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The original metric distance to an actual exponential endpoint is bounded
by its initial metric speed; no completeness or minimizing assumption is needed. -/
theorem riemannianEDistOf_expMap_le
    (g : SmoothRiemannianMetric I M) (p : M) {v : TangentSpace I p}
    (hv : v ∈ expDomain g p) :
    riemannianEDistOf g p (expMap g p v) ≤ ENNReal.ofReal (Real.sqrt (g.inner p v v)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hEnorm : IsMetricNorm g := tensor0SBundle_enorm_eq_riemannianBundle_enorm g
  let γ := radialPath g p v hv
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ.extend (Icc 0 1) :=
    (contMDiffOn_extend_radialPath g p v hv).of_le (by norm_num)
  have hdist := Manifold.riemannianEDist_le_pathELength hγ γ.extend_zero γ.extend_one zero_le_one
  exact hdist.trans_eq (riemannianELength_radialPath g hEnorm p v hv)

end DifferentialGeometry.Geometry.Riemannian.Exponential
end
