import Continuation.SignatureDeRhamZero.Normalization
import Continuation.SignatureDeRhamZero.Contraction
import Continuation.SignatureSmoothContractible.StarConvex
import Mathlib.Analysis.Convex.PathConnected

/-! The original degree-zero integration homomorphism is bijective on nonempty star-convex opens. -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integration is bijective in degree zero on a star-convex open set containing its centre. -/
theorem deRhamHom_zero_bijective_of_starConvex (U : TopologicalSpace.Opens E) {c : E}
    (hU : StarConvex ℝ c (U : Set E)) (hc : c ∈ U) :
    Function.Bijective (deRhamHom (I := 𝓘(ℝ, E)) (M := U) 0) := by
  let p : U := ⟨c, hc⟩
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp (hU.isPathConnected hc).isConnected
  have heval : Function.Bijective (fun f : LocallyConstant U ℝ => f p) := by
    constructor
    · intro f g h
      exact (f.eq_const p).trans ((congrArg (LocallyConstant.const U) h).trans (g.eq_const p).symm)
    · intro r
      exact ⟨LocallyConstant.const U r, rfl⟩
  have hpoint := smoothPointEvaluation_bijective_of_contraction
    (contMDiff_starContraction hU) (starContraction_zero hU hc) (starContraction_one hU)
  refine (hpoint.of_comp_iff' (deRhamHom (I := 𝓘(ℝ, E)) (M := U) 0)).mp ?_
  change Function.Bijective (fun x : deRhamCohomology (IM := 𝓘(ℝ, E)) (M := U) 0 =>
    kroneckerPairing 𝓘(ℝ, E) U 0 (deRhamHom 0 x) (smoothPointClass p))
  simp only [kroneckerPairing_deRhamHom_zero]
  exact heval.comp ((TauCeti.deRhamCohomologyZeroEquiv 𝓘(ℝ, E) U).bijective.comp
    (deRhamCohomologyEquivSmoothForm 𝓘(ℝ, E) U 0).bijective)

end IndexTheory.DeRham
