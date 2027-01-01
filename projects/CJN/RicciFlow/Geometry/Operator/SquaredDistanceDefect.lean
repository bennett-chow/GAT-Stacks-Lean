/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Operator.LocalAffineJets
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative

/-! The actual derivative of |grad h|²-4h is controlled by Hess h-2g.
This is the scalar-defect input to the sharp Poisson regularization argument. -/

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The scalar defect of a candidate squared-distance function. -/
def squaredDistanceDefect (g : SmoothRiemannianMetric I M) (h : M → ℝ) (x : M) : ℝ :=
  normGradSqFun g h x - 4 * h x

omit [T2Space M] in
/-- The scalar defect of a smooth function is itself smooth. -/
theorem squaredDistanceDefect_smooth (g : SmoothRiemannianMetric I M)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (squaredDistanceDefect g h) :=
  (normGradSqFun_contMDiff g hh).sub (contMDiff_const.mul hh)

/-- The actual differential pairs with twice the Hessian defect contracted
against the actual gradient. -/
theorem inner_grad_squaredDistanceDefect (g : SmoothRiemannianMetric I M)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (x : M) (v : TangentSpace I x) :
    g.inner x (gradFun g (squaredDistanceDefect g h) x) v =
      2 * (hessTensorAt g h x - (2 : ℝ) • metricTensor0S g x)
        (vec2 (I := I) v (gradFun g h x)) := by
  have he := normGradSqFun_contMDiff g hh
  have hg : gradFun g (squaredDistanceDefect g h) x =
      gradFun g (normGradSqFun g h) x + (-4 : ℝ) • gradFun g h x := by
    unfold squaredDistanceDefect
    simpa only [one_mul, add_zero, one_smul, neg_mul, sub_eq_add_neg] using
      gradFun_affine_two g 1 (-4) 0 (he.mdifferentiable (by simp) x)
        (hh.mdifferentiable (by simp) x)
  rw [hg]
  simp only [map_add, map_smul, add_apply,
    smul_apply, smul_eq_mul]
  rw [inner_gradFun]
  have hd := mfderiv_inner_gradFun_of_contMDiffOn g isOpen_univ (mem_univ x)
    hh.contMDiffOn hh.contMDiffOn v
  change mfderiv I 𝓘(ℝ, ℝ) (normGradSqFun g h) x v = _ at hd
  rw [hd, Tensor0SSpace.sub_apply, Tensor0SSpace.smul_apply, hessTensorAt_apply,
    metricTensor0S_apply]
  simp only [vec2, Fin.isValue, ite_true, show (1 : Fin 2) ≠ 0 by decide,
    ite_false, smul_eq_mul]
  rw [g.symm x v (gradFun g h x)]
  ring

/-- Pointwise full tensor control of the scalar-defect gradient. The offset
2g is retained; an unshifted Hessian estimate would not give this conclusion. -/
theorem normGradSq_squaredDistanceDefect_le (g : SmoothRiemannianMetric I M)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (x : M) :
    normGradSqFun g (squaredDistanceDefect g h) x ≤
      4 * normSq0S g x 2 (hessTensorAt g h x - (2 : ℝ) • metricTensor0S g x) *
        normGradSqFun g h x := by
  let V := gradFun g (squaredDistanceDefect g h) x
  let A := hessTensorAt g h x - (2 : ℝ) • metricTensor0S g x
  have hV : 0 ≤ g.inner x V V := metric_inner_self_nonneg g x V
  have hA : 0 ≤ normSq0S g x 2 A := normSq0S_nonneg g x 2 A
  have hG : 0 ≤ normGradSqFun g h x := normGradSqFun_nonneg g h x
  have hp : g.inner x V V = 2 * A (vec2 (I := I) V (gradFun g h x)) :=
    inner_grad_squaredDistanceDefect g hh x V
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis g x
  have hb := abs_apply_le_sqrt_normSq0S g x 2 basis hON A
    (vec2 (I := I) V (gradFun g h x))
  have hb' : |A (vec2 (I := I) V (gradFun g h x))| ≤
      Real.sqrt (normSq0S g x 2 A) *
        (Real.sqrt (g.inner x V V) * Real.sqrt (normGradSqFun g h x)) := by
    simpa [Fin.prod_univ_two, vec2, normGradSqFun_def] using hb
  have he : g.inner x V V ≤
      (2 * Real.sqrt (normSq0S g x 2 A) * Real.sqrt (normGradSqFun g h x)) *
        Real.sqrt (g.inner x V V) := by
    calc
      _ = |g.inner x V V| := (abs_of_nonneg hV).symm
      _ = 2 * |A (vec2 (I := I) V (gradFun g h x))| := by rw [hp, abs_mul]; norm_num
      _ ≤ 2 * (Real.sqrt (normSq0S g x 2 A) *
          (Real.sqrt (g.inner x V V) * Real.sqrt (normGradSqFun g h x))) := by gcongr
      _ = _ := by ring
  have hB0 : 0 ≤ 2 * Real.sqrt (normSq0S g x 2 A) *
      Real.sqrt (normGradSqFun g h x) := by positivity
  have hs : Real.sqrt (g.inner x V V) ≤
      2 * Real.sqrt (normSq0S g x 2 A) * Real.sqrt (normGradSqFun g h x) := by
    nlinarith [Real.sqrt_nonneg (g.inner x V V), Real.sq_sqrt hV]
  have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hs
  have heq : (2 * Real.sqrt (normSq0S g x 2 A) * Real.sqrt (normGradSqFun g h x)) *
      (2 * Real.sqrt (normSq0S g x 2 A) * Real.sqrt (normGradSqFun g h x)) =
        4 * normSq0S g x 2 A * normGradSqFun g h x := by
    calc
      _ = 4 * (Real.sqrt (normSq0S g x 2 A)) ^ 2 *
          (Real.sqrt (normGradSqFun g h x)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hA, Real.sq_sqrt hG]
  rw [← pow_two, Real.sq_sqrt hV, heq] at hsq
  exact hsq

end RicciFlow.Geometry.Operator
