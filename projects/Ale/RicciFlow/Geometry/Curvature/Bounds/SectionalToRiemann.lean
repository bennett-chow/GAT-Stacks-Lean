/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Curvature.Algebraic.SectionalNorm
import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! # Full curvature bounds from actual sectional-curvature bounds

The hypotheses concern every genuine two-plane. The conclusion controls the
actual Riemann tensor in the supplied Riemannian metric, independently of the
ambient manifold model norm. Degenerate planes and dimensions zero and one
are handled by the algebraic curvature symmetries.
-/

noncomputable section
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry
open Curvature Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- A sectional bound also bounds the unnormalized sectional quadratic form
on dependent vectors, where the actual curvature numerator vanishes. -/
theorem abs_metricRm04_diagonal_le_of_sectional_bound
    (g : SmoothRiemannianMetric I M) (p : M) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K) (v w : TangentSpace I p) :
    |metricRm04StandardAt g p v w w v| ≤ K * g.inner p v v * g.inner p w w := by
  by_cases hvw : LinearIndependent ℝ ![v, w]
  · have hd := sectionalCurvatureDenominator_pos_of_linearIndependent g p v w hvw
    rw [sectionalCurvatureDenominator_def] at hd
    have hs := hsec v w hvw
    rw [sectionalCurvature_eq_metricRm04StandardAt_div, abs_div, abs_of_pos hd] at hs
    have hb := (div_le_iff₀ hd).mp hs
    nlinarith [mul_nonneg hK (sq_nonneg (g.inner p v w))]
  · rw [metricRm04StandardAt_eq_zero_of_not_linearIndependent g p v w hvw, abs_zero]
    exact mul_nonneg (mul_nonneg hK (metric_inner_self_nonneg g p v))
      (metric_inner_self_nonneg g p w)

/-- The actual four-covariant curvature tensor is bounded by a universal
multiple of a sectional bound in the actual metric fiber norms. -/
theorem abs_metricRm04_le_of_sectional_bound
    (g : SmoothRiemannianMetric I M) (p : M) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K) (u v w z : TangentSpace I p) :
    |metricRm04StandardAt g p u v w z| ≤
      18 * K * Real.sqrt (g.inner p u u) * Real.sqrt (g.inner p v v) *
        Real.sqrt (g.inner p w w) * Real.sqrt (g.inner p z z) := by
  have hB : IsAlgCurvForm (metricRm04StandardAt g p) :=
    mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule g p)
  apply hB.abs_apply_le_of_core_sectional_bound (g.toRiemannianMetric.toCore p) hK
  intro a b
  change |metricRm04StandardAt g p a b a b| ≤ K * g.inner p a a * g.inner p b b
  rw [hB.anti_last a b a b, abs_neg]
  exact abs_metricRm04_diagonal_le_of_sectional_bound g p hK hsec a b

/-- Sectional pinching controls the actual curvature operator on arbitrary
vectors, using only the supplied Riemannian metric for all four norms. -/
theorem sqrt_inner_riemannOp_le_of_sectional_bound
    (g : SmoothRiemannianMetric I M) (p : M) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K) (u v w : TangentSpace I p) :
    let R := riemannOp (Connection.LeviCivita g) p u v w
    Real.sqrt (g.inner p R R) ≤
      18 * K * Real.sqrt (g.inner p u u) * Real.sqrt (g.inner p v v) *
        Real.sqrt (g.inner p w w) := by
  let R := riemannOp (Connection.LeviCivita g) p u v w
  have hb := abs_metricRm04_le_of_sectional_bound g p hK hsec u v w R
  rw [CheegerGromovCompactness.metricRm04StandardAt_eq_inner_riemannOp,
    abs_of_nonneg (metric_inner_self_nonneg g p R)] at hb
  have hs := Real.sq_sqrt (metric_inner_self_nonneg g p R)
  have hn := Real.sqrt_nonneg (g.inner p R R)
  have hc : 0 ≤ 18 * K * Real.sqrt (g.inner p u u) * Real.sqrt (g.inner p v v) *
      Real.sqrt (g.inner p w w) := by positivity
  change Real.sqrt (g.inner p R R) ≤ _
  nlinarith

/-- Sectional pinching bounds the actual Hilbert–Schmidt curvature norm by an
explicit dimensional constant. This is the norm consumed by the existing
intrinsic Jacobi and exponential distortion theorems. -/
theorem sqrt_normSq0S_metricRm04_le_of_sectional_bound
    (g : SmoothRiemannianMetric I M) (p : M) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K) :
    Real.sqrt (Tensor0SBundle.normSq0S g p 4 (metricRm04At g p)) ≤
      18 * (Module.finrank ℝ E : ℝ) ^ 2 * K := by
  classical
  obtain ⟨b, hb⟩ := Tensor0SBundle.exists_orthonormal_basis g p
  have hdiag (i) : g.inner p (b i) (b i) = 1 := by simpa using hb i i
  have hc (s : Fin 4 → Fin (Module.finrank ℝ (TangentSpace I p))) :
      |Tensor0SBundle.tensor0SComponent (metricRm04At g p) b s| ≤ 18 * K := by
    have h := abs_metricRm04_le_of_sectional_bound g p hK hsec
      (b (s 0)) (b (s 1)) (b (s 2)) (b (s 3))
    simp only [hdiag, Real.sqrt_one, mul_one] at h
    have he : (fun i : Fin 4 => b (s i)) = ![b (s 0), b (s 1), b (s 2), b (s 3)] := by
      funext i
      fin_cases i <;> rfl
    change |(metricRm04At g p) (fun i => b (s i))| ≤ _
    rw [he]
    exact h
  have hsq : Tensor0SBundle.normSq0S g p 4 (metricRm04At g p) ≤
      (18 * (Module.finrank ℝ E : ℝ) ^ 2 * K) ^ 2 := by
    rw [Tensor0SBundle.normSq0S_eq_coord g p 4 b _
      (Tensor0SBundle.metricInverseInBasis_of_orthonormal g b hb),
      Tensor0SBundle.coordInner0S_identity_eq_sum_sq]
    calc
      _ ≤ ∑ _s : Fin 4 → Fin (Module.finrank ℝ (TangentSpace I p)), (18 * K) ^ 2 := by
        apply Finset.sum_le_sum
        intro s _
        simpa only [sq_abs] using
          (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 18 * K)).mpr (hc s)
      _ = (18 * (Module.finrank ℝ E : ℝ) ^ 2 * K) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow]
        change (Module.finrank ℝ E : ℝ) ^ 4 * (18 * K) ^ 2 = _
        ring
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

end DifferentialGeometry.Geometry
