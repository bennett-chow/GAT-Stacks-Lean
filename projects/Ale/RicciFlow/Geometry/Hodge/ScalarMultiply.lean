/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.ExteriorDerivative
import RicciFlow.Geometry.Hodge.Codifferential
import DifferentialGeometry.Geometry.Operator.Gradient.Basic
/-!
# Actual smooth scalar multiplication and Hodge product rules

Smooth scalar multiplication preserves actual differential forms and their
support. Every induced alternating connection satisfies its genuine Leibniz
rule. The exterior derivative product formula uses the unnormalized covector
wedge; the geometric codifferential formula has the negative insertion of the
actual metric gradient and no factorial factor. These statements provide
localized smooth tests for the weak Hodge equation.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.DifferentialForm
open Geometry.Connection Geometry.Operator Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Multiply an actual smooth form by an actual smooth scalar function. -/
def scalarMultiply {k : ℕ} (f : C^∞⟮I, M; ℝ⟯)
    (α : DifferentialForm I M k) : DifferentialForm I M k where
  toFun x := f x • α x
  contMDiff_toFun := f.contMDiff.smul_section α.contMDiff_toFun

/-- Actual fiberwise formula for smooth scalar multiplication. -/
@[simp] theorem scalarMultiply_apply {k : ℕ} (f : C^∞⟮I, M; ℝ⟯)
    (α : DifferentialForm I M k) (x : M) : scalarMultiply f α x = f x • α x := rfl

/-- Scalar multiplication of a fixed form as a linear map on smooth functions. -/
def scalarMultiplyLinear {k : ℕ} (α : DifferentialForm I M k) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] DifferentialForm I M k where
  toFun f := scalarMultiply f α
  map_add' f h := by
    ext x v
    change (f x + h x) * α x v = f x * α x v + h x * α x v
    ring
  map_smul' c f := by
    ext x v
    change (c * f x) * α x v = c * (f x * α x v)
    ring

/-- A scalar cutoff controls the support of the multiplied form. -/
theorem tsupport_norm_scalarMultiply_subset {k : ℕ} (f : C^∞⟮I, M; ℝ⟯)
    (α : DifferentialForm I M k) :
    tsupport (fun x => ‖scalarMultiply f α x‖) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  apply subset_tsupport
  contrapose! hx
  simp only [Function.mem_support, scalarMultiply_apply, Function.notMem_support.mp hx,
    zero_smul, norm_zero, ne_eq, not_not]

variable [FiniteDimensional ℝ E] [T2Space M]

/-- Actual covariant Leibniz rule on smooth scalar multiples of forms. -/
theorem alternating_scalarMultiply (D : CovariantDerivative I E (TangentSpace I))
    {k : ℕ} (f : C^∞⟮I, M; ℝ⟯) (α : DifferentialForm I M k) (x : M) :
    D.alternating k (scalarMultiply f α) x =
      f x • D.alternating k α x + (mvfderiv I f x).smulRight (α x) :=
  (D.alternating k).isCovariantDerivativeOnUniv.leibniz
    α.mdifferentiableAt f.mdifferentiableAt (Set.mem_univ x)

omit [T2Space M] in
/-- Actual exterior derivative product rule with no averaging factor. -/
theorem exteriorDerivative_scalarMultiply [BoundarylessManifold I M]
    {k : ℕ} (f : C^∞⟮I, M; ℝ⟯) (α : DifferentialForm I M k) (x : M) :
    exteriorDerivative (scalarMultiply f α) x = f x • exteriorDerivative α x +
      ContinuousAlternatingMap.covectorWedge (mvfderiv I f x) (α x) := by
  classical
  ext v
  have hd (i : Fin (k + 1)) : MDifferentiableAt I 𝓘(ℝ)
      (fun y => α y (fun j => FiberBundle.extend E (v (i.succAbove j)) y)) x :=
    (TensorMultilinear.contMDiffAt_section_apply
      (fun y => (α y).toContinuousMultilinearMap)
      (α.contMDiff_toFun x).alternating_bundle_toMultilinear
      (fun j => FiberBundle.extend E (v (i.succAbove j)))
      (fun j => FiberBundle.contMDiffAt_extend I E (v (i.succAbove j)))).mdifferentiableAt
        (by simp)
  simp only [exteriorDerivative_apply_extend, scalarMultiply_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.covectorWedge, ContinuousAlternatingMap.uncurryFin_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  simp_rw [mvfderiv_mul_apply f.mdifferentiableAt (hd _)]
  simp only [FiberBundle.extend_apply_self, smul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _
  · simp only [zsmul_eq_mul]
    ring
  · congr 1
    exact mul_comm _ _

/-- Actual codifferential product rule, with negative metric-gradient insertion. -/
theorem codifferential_scalarMultiply (g : SmoothRiemannianMetric I M)
    {k : ℕ} (f : C^∞⟮I, M; ℝ⟯) (α : DifferentialForm I M (k + 1)) (x : M) :
    codifferential g (scalarMultiply f α) x =
      f x • codifferential g α x - (α x).curryLeft (gradFun g f x) := by
  classical
  obtain ⟨e, he⟩ := exists_orthonormal_basis g x
  have hc (i) : e.repr (gradFun g f x) i = mvfderiv I f x (e i) := by
    rw [basis_repr_eq_sum_inv_inner g x e identityInvMetric
      (metricInverseInBasis_identity_of_orthonormal g e he)]
    simp only [identityInvMetric, diagonalInvMetric, inner_gradFun]
    change (∑ j, (if i = j then (1 : ℝ) else 0) * mvfderiv I f x (e j)) = _
    simp
  have hv : ∑ i, (mvfderiv I f x (e i) : ℝ) • e i = gradFun g f x := by
    simpa only [hc] using e.sum_repr (gradFun g f x)
  have hsum : ∑ i, mvfderiv I f x (e i) • (α x).curryLeft (e i) =
      (α x).curryLeft (gradFun g f x) := by
    rw [← hv]
    simp only [_root_.map_sum, _root_.map_smul]
  rw [codifferential_apply_orthonormal g (scalarMultiply f α) e he,
    codifferential_apply_orthonormal g α e he, alternating_scalarMultiply]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousAlternatingMap.curryLeft_add, ContinuousAlternatingMap.curryLeft_smul,
    Finset.sum_add_distrib, ← Finset.smul_sum, hsum, neg_add, smul_neg, sub_eq_add_neg]

end DifferentialGeometry.DifferentialForm
