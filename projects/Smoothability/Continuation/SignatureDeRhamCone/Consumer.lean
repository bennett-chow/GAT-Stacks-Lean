import Continuation.SignatureDeRhamCone.All

/-! A closed degree-four form on a convex open ball has an explicit radial primitive. -/
open Set IndexTheory.DeRham
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

example (c : E) {r : ℝ} (hr : 0 < r) (α : E → E [⋀^Fin 4]→L[ℝ] ℝ)
    (hα : ContDiffOn ℝ (⊤ : ℕ∞) α (Metric.ball c r))
    (hd : ∀ x ∈ Metric.ball c r, extDeriv α x = 0) :
    ∃ β : E → E [⋀^Fin 3]→L[ℝ] ℝ, ContDiffOn ℝ (⊤ : ℕ∞) β (Metric.ball c r) ∧
      ∀ x ∈ Metric.ball c r, extDeriv β x = α x :=
  exists_extDeriv_eq_of_starConvex Metric.isOpen_ball
    ((convex_ball c r).starConvex (Metric.mem_ball_self hr)) α hα hd
