/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.L2Pairing
import RicciFlow.Geometry.Hodge.OneForm
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Scalar gradient energy and the normalized one-form pairing

These identities use the supplied metric and actual ordinary exterior
derivative. No global frame or auxiliary parallel connection is needed.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.DifferentialForm
open Geometry.Operator Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The normalized one-form pairing is exactly the metric pairing of the dual vectors. -/
theorem normalizedMetric_inner_one (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M 1) (x : M) :
    (normalizedMetric g 1).inner x (α x) (β x) = oneFormInner g α β x := by
  classical
  obtain ⟨e, he⟩ := Tensor0SBundle.exists_orthonormal_basis g x
  have hc (v : TangentSpace I x) (i) : g.inner x v (e i) = e.repr v i := by
    calc
      g.inner x v (e i) = g.inner x (∑ j, e.repr v j • e j) (e i) := by
        rw [e.sum_repr]
      _ = e.repr v i := by
        simp only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul, he]
        simp
  rw [normalizedMetric_inner_eq_sum g 1 x e he, Tensor0SBundle.sum_fin_one_fun]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
  unfold oneFormInner
  conv_rhs => rw [← e.sum_repr (sharpOneForm g α x)]
  simp only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hc, inner_sharpOneForm, g.symm, inner_sharpOneForm]

variable [I.Boundaryless]

/-- The actual scalar exterior derivative has squared norm equal to the squared metric gradient. -/
theorem normalizedMetric_exteriorDerivative_scalar_self
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    (normalizedMetric g 1).inner x
      (exteriorDerivative (zeroFormLinearEquiv.symm f) x)
      (exteriorDerivative (zeroFormLinearEquiv.symm f) x) = normGradSqFun g f x := by
  rw [normalizedMetric_inner_one]
  change oneFormInner g (exteriorDerivative (ofFunction f f.contMDiff))
    (exteriorDerivative (ofFunction f f.contMDiff)) x = _
  rw [oneFormInner, sharpOneForm_exteriorDerivative_ofFunction]
  rfl

variable [T2Space M] [CompactSpace M]

/-- Integrated scalar exterior energy agrees exactly with the metric gradient energy. -/
theorem l2Pairing_exteriorDerivative_scalar_self
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) :
    l2Pairing g 1 (exteriorDerivative (zeroFormLinearEquiv.symm f))
      (exteriorDerivative (zeroFormLinearEquiv.symm f)) =
      ∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g := by
  rw [l2Pairing_apply]
  simp_rw [normalizedMetric_exteriorDerivative_scalar_self]

end DifferentialGeometry.DifferentialForm
