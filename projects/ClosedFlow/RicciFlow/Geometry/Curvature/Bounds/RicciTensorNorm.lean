/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.Bounds.RicciOperatorNorm
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm

/-! # A dimension-dependent Ricci norm bound from the actual curvature norm -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Curvature
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A coarse all-dimensional Hilbert--Schmidt Ricci bound. The constant suffices
for compactness estimates; no dimension-three reconstruction is used. -/
theorem sqrt_normSq_metricRicci_le_curvDerivNorm
    (g : SmoothRiemannianMetric I M) (x : M) :
    Real.sqrt (normSq0S g x 2 (metricRicciAt g x)) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * curvDerivNorm 0 g x := by
  classical
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis g x
  have hinv := metricInverseInBasis_of_orthonormal g basis hON
  let n := Module.finrank ℝ (TangentSpace I x)
  let B := Real.sqrt (normSq0S g x 4 (metricRm04At g x))
  have hcomp (slots : Fin 2 → Fin n) :
      |component0S basis (metricRicciAt g x) slots| ≤ (n : ℝ)*B := by
    have hv : (fun k => basis (slots k)) = vec2 (basis (slots 0)) (basis (slots 1)) := by
      funext k
      fin_cases k <;> rfl
    simpa only [component0S_apply, hv, Fintype.card_fin] using
      metricRicciComp_le g basis hON (slots 0) (slots 1)
  change Real.sqrt (normSq0S g x 2 (metricRicciAt g x)) ≤ (n : ℝ) ^ 2 * B
  apply (Real.sqrt_le_left (by positivity)).mpr
  rw [normSq0S_identity_eq_sum_sq g x 2 basis hinv]
  calc
    ∑ slots : Fin 2 → Fin n, (component0S basis (metricRicciAt g x) slots) ^ 2
        ≤ ∑ _slots : Fin 2 → Fin n, ((n : ℝ)*B) ^ 2 := by
          apply Finset.sum_le_sum
          intro slots _
          exact (sq_abs _).symm.trans_le
            ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hcomp slots))
    _ = ((n : ℝ) ^ 2 * B) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      ring
end DifferentialGeometry.Geometry.Curvature
