import Continuation.SignatureDeRhamZero.All

/-! Degree-zero integration on the model ball has a unique preimage for each class. -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.DifferentialForm IndexTheory.DeRham TopologicalSpace
open scoped Manifold ContDiff
example (c : ℝ) :
    let U : Opens ℝ := ⟨Metric.ball c 1, Metric.isOpen_ball⟩
    ∀ y : smoothSingularCohomology 𝓘(ℝ) U 0, ∃! x, deRhamHom (I := 𝓘(ℝ)) (M := U) 0 x = y := by
  let U : Opens ℝ := ⟨Metric.ball c 1, Metric.isOpen_ball⟩
  exact (deRhamHom_zero_bijective_of_starConvex U ((convex_ball c 1).starConvex
    (Metric.mem_ball_self zero_lt_one)) (Metric.mem_ball_self zero_lt_one)).existsUnique
