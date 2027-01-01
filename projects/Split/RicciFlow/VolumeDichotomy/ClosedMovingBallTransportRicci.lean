/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CompactCurvatureBounds

/-! # Actual Ricci norm bounds for the local transport hypothesis -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Frobenius Ricci norm, rather than merely the Ricci quadratic form, is
controlled by the full curvature norm required by the heat transport API. -/
theorem closedMovingBall_ricci_norm_le_curvature_norm
    (g : SmoothRiemannianMetric I M) (x : M) :
    Real.sqrt (normSq0S g x 2 (metricRicciAt g x)) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt (normSq0S g x 4 (metricRm04At g x)) := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  have hinv := metricInverseInBasis_of_orthonormal g b hb
  have hc := sqrt_normSq0S_le_card_of_component_bound g x 2 b hinv (metricRicciAt g x)
    ((Module.finrank ℝ E : ℝ) * Real.sqrt (normSq0S g x 4 (metricRm04At g x)))
    (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (fun slots => by
      have hh := metricRicciComp_le g b hb (slots 0) (slots 1)
      have he : (fun a : Fin 2 => b (slots a)) = vec2 (b (slots 0)) (b (slots 1)) := by
        funext a
        fin_cases a <;> rfl
      change |(metricRicciAt g x) (fun a => b (slots a))| ≤ _
      rw [he]
      simp only [Fintype.card_fin] at hh
      change |(metricRicciAt g x) (vec2 (b (slots 0)) (b (slots 1)))| ≤
        (Module.finrank ℝ E : ℝ) * _ at hh
      exact hh)
  simp only [Fintype.card_fun, Fintype.card_fin] at hc
  change Real.sqrt (normSq0S g x 2 (metricRicciAt g x)) ≤
    Real.sqrt (((Module.finrank ℝ E) ^ 2 : ℕ) : ℝ) * _ at hc
  rw [Nat.cast_pow] at hc
  rw [Real.sqrt_sq (Nat.cast_nonneg (Module.finrank ℝ E))] at hc
  simpa only [pow_two, mul_assoc] using hc

end RicciFlow.VolumeDichotomy
