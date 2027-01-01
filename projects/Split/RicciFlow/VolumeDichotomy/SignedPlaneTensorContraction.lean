/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedPlaneTensorConstruction
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.Relowering
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Insertion as an all-covariant metric contraction

These identities hold for arbitrary smooth normal representatives, including
away from their unit-normal neighborhood. Consequently they can be differentiated
as identities of global smooth tensor fields.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Contract a tensor's first slot against a covector, using only tensor
product, a fixed slot permutation, and the inverse metric trace. -/
def signedCovectorInsertion (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A : Tensor0SField (I := I) (M := M) ∞ (s + 1))
    (β : Tensor0SField (I := I) (M := M) ∞ 1) :
    Tensor0SField (I := I) (M := M) ∞ s :=
  metricTraceFirstTwoField g
    (Tensor0SField.domDomCongr ∞ (finRotate (s + 2))
      (tensor0SFieldProduct (s := s + 1) (q := 1) ∞ A β))

private theorem insertion_product_apply {s : ℕ}
    (A : Tensor0SField (I := I) (M := M) ∞ (s + 1))
    (β : Tensor0SField (I := I) (M := M) ∞ 1) (x : M)
    (U V : TangentSpace I x) (tail : Fin s → TangentSpace I x) :
    Tensor0SField.domDomCongr ∞ (finRotate (s + 2))
      (tensor0SFieldProduct (s := s + 1) (q := 1) ∞ A β) x
      (metricTraceInput U V tail) = A x (Fin.cons V tail) * β x ![U] := by
  rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    tensor0SField_product_apply]
  have hrot : (fun i => metricTraceInput U V tail (finRotate (s + 2) i)) =
      Fin.snoc (Fin.cons V tail) U := by
    change (fun i => (Fin.cons U (Fin.cons V tail) : Fin (s + 2) → TangentSpace I x)
      (finRotate (s + 1 + 1) i)) = _
    exact (Fin.snoc_eq_cons_rotate (Fin.cons V tail) U).symm
  change A x (fun i => (fun k => metricTraceInput U V tail
      (finRotate (s + 2) k)) (Fin.castAdd 1 i)) *
    β x (fun i => (fun k => metricTraceInput U V tail
      (finRotate (s + 2) k)) (Fin.natAdd (s + 1) i)) = _
  rw [hrot]
  congr 1
  · congr 1
    funext i
    exact Fin.snoc_castSucc (α := fun _ : Fin (s + 2) => TangentSpace I x)
      U (Fin.cons V tail) i
  · congr 1
    funext i
    fin_cases i
    exact Fin.snoc_last (α := fun _ : Fin (s + 2) => TangentSpace I x)
      U (Fin.cons V tail)

/-- Raising the actual metric dual recovers genuine vector insertion.
No unit-length assumption is used. -/
theorem signedCovectorInsertion_lowered (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A : Tensor0SField (I := I) (M := M) ∞ (s + 1))
    (ν : SmoothTangentField (I := I) (M := M)) :
    signedCovectorInsertion g A (smoothTensorInsertFirst (metricTensorField g) ν) =
      smoothTensorInsertFirst A ν := by
  classical
  ext x tail
  let b := Module.finBasis ℝ (TangentSpace I x)
  let gi := basisInvMetric g x b
  change Tensor0SSpace.eval (signedCovectorInsertion g A
    (smoothTensorInsertFirst (metricTensorField g) ν) x) tail = _
  rw [signedCovectorInsertion, traceField_eq_sum g _ b gi (basisInvMetric_isInverse g x b)]
  change (∑ i, ∑ j, gi i j *
    (Tensor0SField.domDomCongr ∞ (finRotate (s + 2))
      (tensor0SFieldProduct (s := s + 1) (q := 1) ∞ A
        (smoothTensorInsertFirst (metricTensorField g) ν)) x)
      (metricTraceInput (b i) (b j) tail)) = _
  simp only [insertion_product_apply, smoothTensorInsertFirst_apply]
  have hν := raiseAt_lower g x b (ν x)
  rw [raiseAt_eq] at hν
  rw [← tensor0S_curry_apply_cons s (A x) (ν x) tail]
  conv_rhs => rw [← hν,map_sum]
  simp only [_root_.sum_apply, map_smul, Tensor0SSpace.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  change gi j i * ((A x) (Fin.cons (b i) tail) * g.inner x (ν x) (b j)) = _
  have hgi : gi j i = gi i j := basisInvMetric_symm g x b j i
  rw [hgi]
  rw [tensor0S_curry_apply_cons]
  ring

end RicciFlow.VolumeDichotomy
