/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric
import DifferentialGeometry.Geometry.Metric.Construction.SmoothMetricFromCoefficients

/-!
# Smooth metrics as positive symmetric smooth covariant two-tensors

The actual tensor bundle and bundled smooth metric carriers are used throughout.
Currying a covariant two-tensor into a bilinear form commutes with the canonical
local trivializations and preserves smoothness of sections. Positive definite
symmetric smooth tensors therefore construct actual smooth Riemannian metrics,
including the boundedness field of the metric structure. Tensor realization and
this construction are mutually inverse, with their literal pointwise values.

No topology on either space of fields is defined in this algebraic and geometric
layer. Later topology modules may use the symmetric submodule, positive cone,
and canonical equivalence constructed here.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry
namespace Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The actual submodule of symmetric smooth covariant two-tensor fields. -/
def symmetricSubmodule : Submodule ℝ (Tensor0SField (I := I) (M := M) ∞ 2) where
  carrier := {A | ∀ x (v w : TangentSpace I x), A x ![v, w] = A x ![w, v]}
  zero_mem' := fun _ _ _ => rfl
  add_mem' hA hB := by intro x v w; exact congrArg₂ (· + ·) (hA x v w) (hB x v w)
  smul_mem' a A hA := by intro x v w; exact congrArg (a * ·) (hA x v w)

/-- Symmetry is the equality of the two actual tensor evaluations. -/
@[simp] theorem mem_symmetricSubmodule (A : Tensor0SField (I := I) (M := M) ∞ 2) :
    A ∈ symmetricSubmodule ↔ ∀ x (v w : TangentSpace I x), A x ![v, w] = A x ![w, v] :=
  Iff.rfl

/-- Positive definiteness inside the actual symmetric tensor submodule. -/
def positiveCone : Set (symmetricSubmodule (I := I) (M := M)) :=
  {A | ∀ x (v : TangentSpace I x), v ≠ 0 → 0 < A.val x ![v, v]}

/-- A symmetric tensor lies in the positive cone exactly when every nonzero diagonal is positive. -/
@[simp] theorem mem_positiveCone (A : symmetricSubmodule (I := I) (M := M)) :
    A ∈ positiveCone ↔ ∀ x (v : TangentSpace I x), v ≠ 0 → 0 < A.val x ![v, v] := Iff.rfl

/-- The bilinear form obtained by currying an actual covariant two-tensor fiber. -/
def Tensor0SSpace.toBilinear {x : M} (A : Tensor0SSpace 2 I x) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ).toContinuousLinearMap.comp
    ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x A).curryLeft)

/-- Currying preserves the actual tensor value on its two arguments. -/
@[simp] theorem Tensor0SSpace.toBilinear_apply {x : M} (A : Tensor0SSpace 2 I x)
    (v w : TangentSpace I x) : A.toBilinear v w = A ![v, w] := by
  change A (Fin.cons v (fun _ : Fin 1 => w)) = A ![v, w]
  congr 1
  ext i
  fin_cases i <;> rfl


private local instance modelDualNormedAddCommGroup : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance modelDualNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private local instance modelBilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance modelBilinearNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- Continuous linear currying from model two-tensors to model bilinear forms. -/
def bilinearCurry : (E [×2]→L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ E (E [×1]→L[ℝ] ℝ) (E →L[ℝ] ℝ)
    (continuousMultilinearCurryFin1 ℝ E ℝ).toContinuousLinearMap).comp
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => E) ℝ).toContinuousLinearMap

/-- Model currying is the literal evaluation on the ordered pair of arguments. -/
@[simp] theorem bilinearCurry_apply (A : E [×2]→L[ℝ] ℝ) (v w : E) :
    bilinearCurry A v w = A ![v, w] := by
  change A (Fin.cons v (fun _ : Fin 1 => w)) = A ![v, w]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Currying an actual tensor commutes with the canonical local bundle coordinates. -/
theorem Tensor0SSpace.toBilinear_trivializationAt {x₀ x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (A : Tensor0SSpace 2 I x) (v w : E) :
    letI := tensor0SBundleTopology (I := I) (M := M) 2
    ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀)
      ⟨x, A.toBilinear⟩).2 v w =
    ((trivializationAt (Tensor0SModel 2 ℝ E)
      (fun y => Tensor0SSpace 2 I y) x₀) ⟨x, A⟩).2 ![v, w] := by
  rw [BilinearForm.trivializationAt_apply (I := I) x₀ hx,
    Tensor0SSpace.toBilinear_apply, Tensor0SSpace.trivializationAt_apply]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- The bilinear-form section obtained from a smooth two-tensor is genuinely smooth. -/
theorem Tensor0SField.contMDiff_toBilinear
    (A : Tensor0SField (I := I) (M := M) ∞ 2) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (A x).toBilinear) := by
  intro x₀
  rw [contMDiffAt_section]
  have hA := (contMDiffAt_section x₀).mp A.contMDiff.contMDiffAt
  have hB := (bilinearCurry (E := E)).contMDiffAt.comp x₀ hA
  refine hB.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I) x₀)] with x hx
  ext v w
  dsimp only [Function.comp_apply]
  rw [bilinearCurry_apply, Tensor0SSpace.toBilinear_trivializationAt hx]

/-- A metric realizes a symmetric covariant two-tensor. -/
theorem metricTensorField_mem_symmetricSubmodule (g : SmoothRiemannianMetric I M) :
    metricTensorField g ∈ symmetricSubmodule := by
  intro x v w
  simp only [metricTensorField_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact g.symm x v w
end Tensor0SBundle

namespace SmoothRiemannianMetric
open Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The actual metric tensor, with its proved symmetry and positive definiteness. -/
def toPositiveTensor (g : SmoothRiemannianMetric I M) :
    positiveCone (I := I) (M := M) :=
  ⟨⟨metricTensorField g, metricTensorField_mem_symmetricSubmodule g⟩, by
    intro x v hv
    simpa only [metricTensorField_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] using g.pos x v hv⟩

/-- The positive tensor of a metric is the pinned metric tensor field. -/
@[simp] theorem toPositiveTensor_val (g : SmoothRiemannianMetric I M) :
    (toPositiveTensor g).val.val = metricTensorField g := rfl

/-- Construct a smooth metric from a positive symmetric smooth tensor, including the
boundedness field forced by finite-dimensional positive definiteness. -/
def ofPositiveTensor (A : positiveCone (I := I) (M := M)) : SmoothRiemannianMetric I M where
  inner x := (A.val.val x).toBilinear
  symm x v w := by
    simp only [Tensor0SSpace.toBilinear_apply]
    exact A.val.property x v w
  pos x v hv := by
    rw [Tensor0SSpace.toBilinear_apply]
    exact A.property x v hv
  isVonNBounded x := Geometry.posDef_isVonNBounded (A.val.val x).toBilinear
    (by intro v hv; rw [Tensor0SSpace.toBilinear_apply]; exact A.property x v hv)
  contMDiff := A.val.val.contMDiff_toBilinear

/-- The reconstructed metric has exactly the given tensor as its inner product. -/
@[simp] theorem ofPositiveTensor_inner (A : positiveCone (I := I) (M := M))
    (x : M) (v w : TangentSpace I x) :
    (ofPositiveTensor A).inner x v w = A.val.val x ![v, w] :=
  Tensor0SSpace.toBilinear_apply _ _ _

/-- Reconstructing a metric from its actual tensor returns the original metric. -/
@[simp] theorem ofPositiveTensor_toPositiveTensor (g : SmoothRiemannianMetric I M) :
    ofPositiveTensor (toPositiveTensor g) = g := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp only [ofPositiveTensor_inner, toPositiveTensor_val, metricTensorField_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Taking the tensor of the reconstructed metric returns the original positive tensor. -/
@[simp] theorem toPositiveTensor_ofPositiveTensor (A : positiveCone (I := I) (M := M)) :
    toPositiveTensor (ofPositiveTensor A) = A := by
  apply Subtype.ext
  apply Subtype.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousMultilinearMap.ext
  intro v
  change metricTensorField (ofPositiveTensor A) x v = A.val.val x v
  rw [metricTensorField_apply, ofPositiveTensor_inner]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Actual smooth metrics are canonically equivalent to positive symmetric smooth tensors. -/
def equivPositiveTensor : SmoothRiemannianMetric I M ≃ positiveCone (I := I) (M := M) where
  toFun := toPositiveTensor
  invFun := ofPositiveTensor
  left_inv := ofPositiveTensor_toPositiveTensor
  right_inv := toPositiveTensor_ofPositiveTensor

/-- The forward equivalence is the actual pinned metric tensor realization. -/
@[simp] theorem equivPositiveTensor_apply (g : SmoothRiemannianMetric I M) :
    (equivPositiveTensor g).val.val = metricTensorField g := rfl

/-- The inverse equivalence realizes the original tensor on every pair of tangent vectors. -/
@[simp] theorem equivPositiveTensor_symm_inner
    (A : positiveCone (I := I) (M := M)) (x : M) (v w : TangentSpace I x) :
    (equivPositiveTensor.symm A).inner x v w = A.val.val x ![v, w] :=
  ofPositiveTensor_inner A x v w
end SmoothRiemannianMetric
end DifferentialGeometry
