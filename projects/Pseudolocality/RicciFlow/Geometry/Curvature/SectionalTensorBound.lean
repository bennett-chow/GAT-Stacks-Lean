/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Curvature.Algebraic.SectionalBounds
import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
import DifferentialGeometry.Geometry.Curvature.SectionalOrthonormalization
import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.Frame
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! # A sectional-curvature bound controls the full curvature tensor -/
set_option autoImplicit false
noncomputable section
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Curvature
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A bound on genuine sectional planes controls their unnormalized curvature
contraction; dependent pairs are handled by the algebraic curvature symmetries. -/
theorem abs_metricRm_sectional_pair_le
    (g : SmoothRiemannianMetric I M) (x : M) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ v w : TangentSpace I x, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g x v w| ≤ K) (v w : TangentSpace I x) :
    |metricRm04StandardAt g x v w w v| ≤ K * (g.inner x v v * g.inner x w w) := by
  by_cases hlin : LinearIndependent ℝ ![v, w]
  · have hΔ := DifferentialGeometry.Geometry.gram_determinant_pos g x v w hlin
    have hs := hsec v w hlin
    rw [sectionalCurvature_eq_metricRm04StandardAt_div, abs_div, abs_of_pos hΔ] at hs
    have hh := (div_le_iff₀ hΔ).mp hs
    exact hh.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hK)
  · rw [DifferentialGeometry.Geometry.metricRm04StandardAt_eq_zero_of_not_linearIndependent
      g x v w hlin, abs_zero]
    exact mul_nonneg hK (mul_nonneg
      (metric_inner_self_nonneg g x v) (metric_inner_self_nonneg g x w))


/-- A sectional bound yields a dimension-dependent full curvature norm bound.
The proof includes dimension one and requires no curvature derivatives. -/
theorem rmNorm_le_of_sectional_bound
    (g : SmoothRiemannianMetric I M) (x : M) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ v w : TangentSpace I x, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g x v w| ≤ K) :
    Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤
      Real.sqrt (Fintype.card (Fin 4 → Fin (Module.finrank ℝ E)) : ℝ) * (72 * K) := by
  classical
  let B := fun a b c d : E => metricRm04StandardAt g x
    (normalFrame g x a) (normalFrame g x b) (normalFrame g x c) (normalFrame g x d)
  have hB0 : IsAlgCurvForm (metricRm04StandardAt g x) :=
    mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
  have hB : IsAlgCurvForm B := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a a' b c d
      dsimp only [B]
      rw [map_add, hB0.add_left]
    · intro t a b c d
      dsimp only [B]
      rw [map_smul, hB0.smul_left]
    · intro a b c d; exact hB0.anti_first _ _ _ _
    · intro a b c d; exact hB0.anti_last _ _ _ _
    · intro a b c d; exact hB0.bianchi _ _ _ _
  have hd (a b : E) (ha : ‖a‖ ≤ 2) (hb : ‖b‖ ≤ 2) : |B a b a b| ≤ 16 * K := by
    have hp := abs_metricRm_sectional_pair_le g x hK hsec (normalFrame g x a) (normalFrame g x b)
    rw [normalFrame_normSq, normalFrame_normSq] at hp
    have he : |B a b a b| = |B a b b a| := by rw [hB.anti_last, abs_neg]
    rw [he]
    change |metricRm04StandardAt g x _ _ _ _| ≤ _
    have ha2 : ‖a‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg a]
    have hb2 : ‖b‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg b]
    have hab : ‖a‖ ^ 2 * ‖b‖ ^ 2 ≤ 16 :=
      (mul_le_mul ha2 hb2 (sq_nonneg _) (by norm_num)).trans_eq (by norm_num)
    exact hp.trans (by nlinarith [mul_le_mul_of_nonneg_left hab hK])
  let basis := normalBasis g x
  have hinv := metricInverseInBasis_of_orthonormal g basis (normalBasis_inner g x)
  apply sqrt_normSq0S_le_card_of_component_bound g x 4 basis hinv (metricRm04At g x)
    (72 * K) (by positivity)
  intro slots
  have hb := algebraic_curvature_bound_of_diagonal_bound hB hd
    (x := stdOrthonormalBasis ℝ E (slots 0)) (y := stdOrthonormalBasis ℝ E (slots 1))
    (z := stdOrthonormalBasis ℝ E (slots 2)) (w := stdOrthonormalBasis ℝ E (slots 3))
    (by simp) (by simp) (by simp) (by simp)
  have he : component0S basis (metricRm04At g x) slots =
      B (stdOrthonormalBasis ℝ E (slots 0)) (stdOrthonormalBasis ℝ E (slots 1))
        (stdOrthonormalBasis ℝ E (slots 2)) (stdOrthonormalBasis ℝ E (slots 3)) := by
    simp only [B, normalFrame_basis, metricRm04StandardAt_apply, component0S_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [he]
  convert hb using 1
  ring

end RicciFlow.Geometry.Curvature
