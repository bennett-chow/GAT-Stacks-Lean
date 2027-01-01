import Continuation.SignatureDeRhamLocal.All

/-! Every smooth singular degree-two class on a Euclidean four-ball integrates uniquely. -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.DifferentialForm IndexTheory.DeRham TopologicalSpace
open scoped Manifold ContDiff
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "I" => 𝓘(ℝ, E)

example (c : E) {r : ℝ} (hr : 0 < r) :
    let U : Opens E := ⟨Metric.ball c r, Metric.isOpen_ball⟩
    ∀ y : smoothSingularCohomology I U 2, ∃! x : deRhamCohomology (IM := I) (M := U) 2,
      deRhamHom 2 x = y := by
  let U : Opens E := ⟨Metric.ball c r, Metric.isOpen_ball⟩
  exact (deRhamHom_bijective_of_starConvex U ((convex_ball c r).starConvex
    (Metric.mem_ball_self hr)) (Metric.mem_ball_self hr) 2).existsUnique
