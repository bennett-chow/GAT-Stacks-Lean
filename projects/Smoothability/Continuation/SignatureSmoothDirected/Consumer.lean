import Continuation.SignatureSmoothDirected.All

/-! Comparison on the complement of a closed set, including complements with holes. -/
noncomputable section
open Set TopologicalSpace IndexTheory.DeRham
open scoped Manifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

example (K : Set E) (hK : IsClosed K) (k : ℕ) :
    let U : Opens E := ⟨Kᶜ, hK.isOpen_compl⟩
    Function.Bijective (smoothToSingularHomologyMap (I := 𝓘(ℝ, E)) (M := U) k) :=
  smoothToSingularHomologyMap_bijective_open_normedSpace ⟨Kᶜ, hK.isOpen_compl⟩ k
