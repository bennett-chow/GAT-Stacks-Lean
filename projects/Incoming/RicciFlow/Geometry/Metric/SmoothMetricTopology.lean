/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothSymmetricTensorTopology
import RicciFlow.Geometry.Metric.SmoothMetricTensorEquiv
import DifferentialGeometry.Geometry.Metric.Scaling

/-!
# The smooth topology on the existing Riemannian metric carrier

The topology is induced by the actual covariant metric tensor in the independently
constructed component-jet topology. The existing geometric tensor equivalence
then gives a homeomorphism with the genuine positive symmetric tensor cone.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.SmoothRiemannianMetric

variable {E M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [TopologicalSpace P]

/-- The smooth metric topology, induced by the actual metric tensor field. -/
instance instTopologicalSpace : TopologicalSpace (SmoothRiemannianMetric 𝓘(ℝ, E) M) :=
  TopologicalSpace.induced (metricTensorField (I := 𝓘(ℝ, E)) (M := M)) inferInstance

/-- Continuity of a metric family is exactly continuity of its actual tensor fields. -/
theorem continuous_iff_metricTensorField (g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    Continuous g ↔ Continuous (fun p => metricTensorField (g p)) := by
  change Continuous[_, TopologicalSpace.induced
    (metricTensorField (I := 𝓘(ℝ, E)) (M := M)) inferInstance] g ↔ _
  exact continuous_induced_rng

/-- The actual tensor realization of smooth metrics is continuous. -/
theorem continuous_metricTensorField :
    Continuous (metricTensorField (I := 𝓘(ℝ, E)) (M := M)) :=
  (continuous_iff_metricTensorField id).mp continuous_id

/-- A metric family is continuous precisely when all of its genuine spatial
component jets are jointly continuous, for an arbitrary topological parameter space. -/
theorem continuous_iff_joint_componentJet (g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    Continuous g ↔ ∀ (c : SmoothTensorTopology.ChartFrame E M) i j,
      Continuous (fun z : P × c.chart.val.target =>
        SmoothTensorTopology.componentJet c i j (metricTensorField (g z.1)) z.2) := by
  rw [continuous_iff_metricTensorField, SmoothTensorTopology.continuous_iff_joint_componentJet]

/-- The metric-to-positive-tensor map is continuous in the actual subtype topology. -/
theorem continuous_toPositiveTensor :
    Continuous (toPositiveTensor (I := 𝓘(ℝ, E)) (M := M)) :=
  (continuous_metricTensorField.subtype_mk _).subtype_mk _

/-- Reconstructing the actual smooth metric from a positive tensor is continuous. -/
theorem continuous_ofPositiveTensor :
    Continuous (ofPositiveTensor (I := 𝓘(ℝ, E)) (M := M)) := by
  apply (continuous_iff_metricTensorField _).mpr
  have heq (A : positiveCone (I := 𝓘(ℝ, E)) (M := M)) :
      metricTensorField (ofPositiveTensor A) = A.val.val :=
    congrArg (fun B => B.val.val) (toPositiveTensor_ofPositiveTensor A)
  simpa only [heq, Function.comp_def] using
    (continuous_subtype_val.comp continuous_subtype_val :
      Continuous (fun A : positiveCone (I := 𝓘(ℝ, E)) (M := M) => A.val.val))

/-- Smooth metrics are homeomorphic to the actual positive symmetric tensor cone. -/
def homeomorphPositiveTensor :
    SmoothRiemannianMetric 𝓘(ℝ, E) M ≃ₜ positiveCone (I := 𝓘(ℝ, E)) (M := M) where
  toEquiv := equivPositiveTensor
  continuous_toFun := continuous_toPositiveTensor
  continuous_invFun := continuous_ofPositiveTensor

/-- The forward homeomorphism is exactly the pinned tensor realization. -/
@[simp] theorem homeomorphPositiveTensor_apply (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    (homeomorphPositiveTensor g).val.val = metricTensorField g := rfl

/-- The inverse homeomorphism has the prescribed inner product at every tangent pair. -/
@[simp] theorem homeomorphPositiveTensor_symm_inner
    (A : positiveCone (I := 𝓘(ℝ, E)) (M := M)) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    (homeomorphPositiveTensor.symm A).inner x v w = A.val.val x ![v, w] :=
  ofPositiveTensor_inner A x v w

/-- A continuous positive scalar family and a continuous metric family give a
continuous family of their actual metric rescalings. -/
theorem continuous_scaleMetric (a : P → ℝ) (ha : ∀ p, 0 < a p) (hca : Continuous a)
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M) (hcg : Continuous g) :
    Continuous (fun p => scaleMetric (a p) (ha p) (g p)) := by
  apply (continuous_iff_metricTensorField _).mpr
  have heq (p : P) : metricTensorField (scaleMetric (a p) (ha p) (g p)) =
      a p • metricTensorField (g p) := by
    ext x v
    simp only [metricTensorField_apply, scaleMetric_inner,
      ContMDiffSection.coe_smul, Pi.smul_apply, Tensor0SSpace.smul_apply, smul_eq_mul]
  exact (hca.smul (continuous_metricTensorField.comp hcg)).congr (fun p => (heq p).symm)

end DifferentialGeometry.SmoothRiemannianMetric
