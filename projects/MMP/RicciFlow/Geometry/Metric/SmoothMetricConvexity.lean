/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.SmoothMetricTopology
import DifferentialGeometry.Geometry.Metric.Construction.ConvexCombination
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Homotopy.Contractible

/-!
# Convex interpolation and contraction of smooth Riemannian metrics

The actual positive symmetric tensor cone is convex. Its tensor interpolation
constructs an existing smooth metric and agrees with the pinned `convexComb`
constructor, with the weight chosen to run from the first metric to the second.

In the boundaryless smooth metric topology, interpolation is jointly continuous
and commutes with every genuine component jet. It provides an explicit strong
contraction to any supplied metric. Neither compactness nor a metric-existence
assumption beyond that supplied metric is needed.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
section Algebra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace Tensor0SBundle

/-- The positive definite cone in the actual symmetric tensor submodule is convex. -/
theorem convex_positiveCone : Convex ℝ (positiveCone (I := I) (M := M)) := by
  intro A hA B hB a b ha hb hab x v hv
  change 0 < a * A.val x ![v, v] + b * B.val x ![v, v]
  by_cases ha0 : a = 0
  · subst a
    have hb1 : b = 1 := by simpa using hab
    simpa only [zero_mul, zero_add, hb1, one_mul] using hB x v hv
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) (hA x v hv))
      (mul_nonneg hb (hB x v hv).le)

end Tensor0SBundle
namespace SmoothRiemannianMetric

/-- The metric with tensor `(1 - t) • metricTensorField g + t • metricTensorField h`. -/
def interpolate (g h : SmoothRiemannianMetric I M) (t : unitInterval) :
    SmoothRiemannianMetric I M :=
  ofPositiveTensor ⟨(1 - (t : ℝ)) • (toPositiveTensor g).val +
    (t : ℝ) • (toPositiveTensor h).val,
    convex_positiveCone (toPositiveTensor g).property (toPositiveTensor h).property
      (unitInterval.one_minus_nonneg t) (unitInterval.nonneg t) (sub_add_cancel 1 (t : ℝ))⟩

/-- Interpolation has precisely the convex combination of the two actual metric tensors. -/
theorem metricTensorField_interpolate (g h : SmoothRiemannianMetric I M)
    (t : unitInterval) :
    metricTensorField (interpolate g h t) =
      (1 - (t : ℝ)) • metricTensorField g + (t : ℝ) • metricTensorField h :=
  congrArg (fun A : positiveCone (I := I) (M := M) => A.val.val)
    (toPositiveTensor_ofPositiveTensor _)

/-- Interpolation has the prescribed inner product at every pair of tangent vectors. -/
theorem interpolate_inner (g h : SmoothRiemannianMetric I M) (t : unitInterval)
    (x : M) (v w : TangentSpace I x) :
    (interpolate g h t).inner x v w =
      (1 - (t : ℝ)) * g.inner x v w + (t : ℝ) * h.inner x v w := by
  simp only [interpolate, ofPositiveTensor_inner, Submodule.coe_add, Submodule.coe_smul,
    ContMDiffSection.coe_add, ContMDiffSection.coe_smul, Pi.add_apply, Pi.smul_apply,
    Tensor0SSpace.add_apply, Tensor0SSpace.smul_apply, toPositiveTensor_val,
    metricTensorField_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]

private theorem interpolationWeight_mem (t : unitInterval) :
    1 - (t : ℝ) ∈ Icc (0 : ℝ) 1 :=
  ⟨unitInterval.one_minus_nonneg t, unitInterval.one_minus_le_one t⟩

/-- Tensor interpolation agrees with the existing metric construction at constant weight `1 - t`. -/
theorem interpolate_eq_convexComb (g h : SmoothRiemannianMetric I M) (t : unitInterval) :
    interpolate g h t = g.convexComb h (fun _ => 1 - (t : ℝ)) contMDiff_const
      (fun _ => interpolationWeight_mem t) := by
  apply ext_inner
  intro x v w
  rw [interpolate_inner, convexComb_inner]
  simp only [smul_eq_mul, sub_sub_cancel]

/-- Interpolation starts at the first metric. -/
@[simp] theorem interpolate_zero (g h : SmoothRiemannianMetric I M) :
    interpolate g h 0 = g := by
  apply ext_inner
  intro x v w
  simp [interpolate_inner]

/-- Interpolation ends at the second metric. -/
@[simp] theorem interpolate_one (g h : SmoothRiemannianMetric I M) :
    interpolate g h 1 = h := by
  apply ext_inner
  intro x v w
  simp [interpolate_inner]

/-- Interpolating a metric with itself fixes it at every parameter. -/
@[simp] theorem interpolate_self (g : SmoothRiemannianMetric I M) (t : unitInterval) :
    interpolate g g t = g := by
  apply ext_inner
  intro x v w
  rw [interpolate_inner]
  ring

end SmoothRiemannianMetric
end Algebra

namespace SmoothRiemannianMetric
variable {E M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [TopologicalSpace P]

/-- Every actual component derivative commutes with interpolation. The interpolation parameter
is constant in the spatial variable; the equality is between compact-open continuous jet maps. -/
theorem componentJet_interpolate (c : SmoothTensorTopology.ChartFrame E M)
    (i : Fin (Module.finrank ℝ (Tensor0SModel 2 ℝ E))) (j : ℕ)
    (g h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (t : unitInterval) :
    SmoothTensorTopology.componentJet c i j (metricTensorField (interpolate g h t)) =
      (1 - (t : ℝ)) • SmoothTensorTopology.componentJet c i j (metricTensorField g) +
        (t : ℝ) • SmoothTensorTopology.componentJet c i j (metricTensorField h) := by
  rw [metricTensorField_interpolate, map_add, map_smul, map_smul]

/-- Metric interpolation is jointly continuous in both metrics and the interval parameter. -/
theorem continuous_interpolate : Continuous
    (fun z : (SmoothRiemannianMetric 𝓘(ℝ, E) M ×
        SmoothRiemannianMetric 𝓘(ℝ, E) M) × unitInterval =>
      interpolate z.1.1 z.1.2 z.2) := by
  apply (continuous_iff_metricTensorField _).mpr
  simp only [metricTensorField_interpolate]
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      (continuous_metricTensorField.comp continuous_fst.fst)).add
    ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_metricTensorField.comp continuous_fst.snd))

/-- Continuous families of two metrics and an interval parameter interpolate continuously
over an arbitrary topological parameter space. -/
theorem continuous_interpolate_family (g h : P → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (t : P → unitInterval) (hg : Continuous g) (hh : Continuous h) (ht : Continuous t) :
    Continuous (fun p => interpolate (I := 𝓘(ℝ, E)) (g p) (h p) (t p)) := by
  apply (continuous_iff_metricTensorField _).mpr
  simp only [metricTensorField_interpolate]
  exact ((continuous_const.sub (continuous_subtype_val.comp ht)).smul
      (continuous_metricTensorField.comp hg)).add
    ((continuous_subtype_val.comp ht).smul (continuous_metricTensorField.comp hh))

/-- The explicit homotopy from the identity on smooth metrics to the constant supplied metric. -/
def contraction (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    ContinuousMap.Homotopy (ContinuousMap.id (SmoothRiemannianMetric 𝓘(ℝ, E) M))
      (ContinuousMap.const _ g) where
  toFun z := interpolate z.2 g z.1
  continuous_toFun := continuous_interpolate_family _ _ _
    continuous_snd continuous_const continuous_fst
  map_zero_left h := interpolate_zero h g
  map_one_left h := interpolate_one h g

/-- The contraction is the actual interpolation, with its time and metric arguments fixed. -/
@[simp] theorem contraction_apply (g h : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (t : unitInterval) : contraction g (t, h) = interpolate h g t := rfl

/-- The contraction fixes its base metric at every time. -/
theorem contraction_self (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (t : unitInterval) : contraction g (t, g) = g := interpolate_self g t

/-- The existing smooth metric space is contractible whenever a base metric is supplied. -/
theorem contractibleSpace (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    ContractibleSpace (SmoothRiemannianMetric 𝓘(ℝ, E) M) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨g, ⟨contraction g⟩⟩

end SmoothRiemannianMetric
end DifferentialGeometry
