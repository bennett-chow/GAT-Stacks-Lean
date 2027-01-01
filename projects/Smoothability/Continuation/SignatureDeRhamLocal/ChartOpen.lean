import Continuation.SignatureDeRhamLocal.Positive
import Continuation.SignatureDeRhamLocal.Cocycles
import Continuation.SignatureDeRhamZero.StarConvex

/-! The original integration map on every degree of an actual star-convex open submanifold. -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm Set TopologicalSpace
open scoped Manifold ContDiff
namespace IndexTheory.DeRham
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A closed form on a nonempty open star-convex set is determined up to exact forms by
its integrals, and every smooth singular cohomology class occurs. -/
theorem deRhamHom_bijective_of_starConvex (U : Opens E) {c : E}
    (hU : StarConvex ℝ c (U : Set E)) (hc : c ∈ U) (k : ℕ) :
    Function.Bijective (deRhamHom (I := 𝓘(ℝ, E)) (M := U) k) := by
  cases k with
  | zero => exact deRhamHom_zero_bijective_of_starConvex U hU hc
  | succ k =>
    have := subsingleton_deRhamCohomology_succ_of_starConvex U hU k
    have := subsingleton_smoothSingularCohomology_of_contraction (contMDiff_starContraction hU)
      (starContraction_zero hU hc) (starContraction_one hU) k
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ y⟩⟩
end IndexTheory.DeRham
