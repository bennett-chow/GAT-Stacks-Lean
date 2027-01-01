import Continuation.SignatureSmoothContractible.All

/-! The actual smooth homology comparison on nonempty open norm balls in every degree. -/
noncomputable section
open Set IndexTheory.DeRham
open scoped Manifold ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

example (x : E) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    let U : TopologicalSpace.Opens E := ⟨Metric.ball x r, Metric.isOpen_ball⟩
    Function.Bijective (smoothToSingularHomologyMap (I := 𝓘(ℝ, E)) (M := U) k) := by
  exact smoothToSingularHomologyMap_bijective_of_starConvex ((convex_ball x r).starConvex
    (Metric.mem_ball_self hr)) (Metric.mem_ball_self hr) k
