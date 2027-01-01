/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.CylinderReaction
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.DeviationEquation
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricCongr

/-! # Two-tensor matrix computations in actual orthonormal frames -/

noncomputable section
open Set Manifold Filter
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Tensor.Coordinates
namespace BryantBlueprint
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} {x : M}
  (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x))

omit [T3Space M] [IsManifold I₄ ∞ M] in
/-- A two-tensor evaluated in both slots against a basis. -/
def tensorFrameEntries (A : Tensor0SSpace 2 I₄ x) : FrameMatrix :=
  fun a b => A (vec2 (I := I₄) (e a) (e b))

omit [T3Space M] in
/-- The matrix scalar product computes the actual tensor inner product. -/
theorem inner0S_eq_frameInner (he : BryantComparison.IsMetricOrthonormal g x e)
    (A B : Tensor0SSpace 2 I₄ x) :
    inner0S g x 2 A B = frameInner (tensorFrameEntries e A) (tensorFrameEntries e B) := by
  rw [inner0S_identity_eq_sum g x 2 e (metricInverseInBasis_of_orthonormal g e he)]
  let F := fun p : Fin 4 × Fin 4 => tensorFrameEntries e A p.1 p.2 * tensorFrameEntries e B p.1 p.2
  rw [Fintype.sum_equiv (finTwoArrowEquiv (Fin 4)) _ F]
  · unfold F frameInner; rw [Fintype.sum_prod_type]
  · intro i
    dsimp only [F, tensorFrameEntries]
    simp only [component0S_apply]
    have hi : (fun j : Fin 2 => e (i j)) =
        vec2 (I := I₄) (e ((finTwoArrowEquiv (Fin 4) i).1))
          (e ((finTwoArrowEquiv (Fin 4) i).2)) := by
      funext j; fin_cases j <;> rfl
    rw [hi]

omit [T3Space M] in
theorem normSq0S_eq_frameInner (he : BryantComparison.IsMetricOrthonormal g x e)
    (A : Tensor0SSpace 2 I₄ x) : normSq0S g x 2 A = frameInner (tensorFrameEntries e A)
      (tensorFrameEntries e A) := inner0S_eq_frameInner e he A A

omit [T3Space M] in
/-- Each matrix entry of a two-tensor is bounded by its intrinsic norm. -/
theorem abs_frameEntry_le_tensor_norm (he : BryantComparison.IsMetricOrthonormal g x e)
    (A : Tensor0SSpace 2 I₄ x) (a b : Fin 4) :
    |tensorFrameEntries e A a b| ≤ √(normSq0S g x 2 A) := by
  have hu (a) : g.inner x (e a) (e a) = 1 := by simpa only [ite_true] using he a a
  simpa [tensorFrameEntries, vec2, Fin.prod_univ_two, hu] using
    abs_apply_le_sqrt_normSq0S g x 2 e he A (vec2 (I := I₄) (e a) (e b))

omit [T3Space M] in
private theorem df_frame (q : ℝ) (hX : gradFun g f x = q • e 0)
    (he : BryantComparison.IsMetricOrthonormal g x e) (a : Fin 4) :
    g.inner x (gradFun g f x) (e a) = if a = 0 then q else 0 := by
  rw [hX, (g.inner x).map_smul, smul_apply, smul_eq_mul, he 0 a]
  by_cases ha : a = 0 <;> simp [ha, Ne.symm]

/-- In a gradient-adapted frame, the exact transverse tensor is diagonal. -/
theorem transverseMatrix_eq (hs : SteadySolitonEquations g f) {q : ℝ}
    (he : BryantComparison.IsMetricOrthonormal g x e) (hX : gradFun g f x = q • e 0)
    (a b : Fin 4) :
    g.inner x (e a) (e b) - g.inner x (gradFun g f x) (e a) * g.inner x (gradFun g f x) (e b) =
      transverseMatrix (metricScalarAt g x) a b := by
  rw [df_frame e q hX he, df_frame e q hX he, he a b]
  have hham := hs.hamilton x
  rw [hX, (g.inner x).map_smul, smul_apply, (g.inner x (e 0)).map_smul, smul_eq_mul, smul_eq_mul,
    he 0 0] at hham
  simp only [ite_true, mul_one] at hham
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  all_goals simp [ha, hb, transverseMatrix, Ne.symm] <;> linarith

/-- The frame trace of the true deviation. -/
theorem sum_brendleDeviation_frame (hs : SteadySolitonEquations g f)
    (he : BryantComparison.IsMetricOrthonormal g x e) :
    ∑ a, tensorFrameEntries e (brendleDeviation g f x) a a = -(metricScalarAt g x)^2 := by
  have ht := hs.trace_brendleDeviation x
  rw [metricTracePair0SAt_eq_sum_basis g e _ (metricInverseInBasis_of_orthonormal g e he)] at ht
  simpa only [tensorFrameEntries, identityInvMetric, diagonalInvMetric, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] using ht

end BryantBlueprint
