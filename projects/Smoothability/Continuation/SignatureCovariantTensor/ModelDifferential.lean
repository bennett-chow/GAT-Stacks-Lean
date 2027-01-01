import Continuation.SignatureCovariantTensor.CovariantModel
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap

/-! Differentiation of the original covariant tensor model on moving arguments. -/

noncomputable section
open DifferentialGeometry.Tensor0SBundle
open scoped BigOperators
namespace DifferentialGeometry.TensorLieDeriv
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

theorem fderivWithin_tensor0SModel_eval_slots {s : ℕ}
    (α : E → Tensor0SModel (𝕜 := 𝕜) (E := E) s)
    (V : Fin s → E → E)
    (u : Set E) (y Xy : E)
    (hα : DifferentiableWithinAt 𝕜 α u y)
    (hV : ∀ a : Fin s, DifferentiableWithinAt 𝕜 (V a) u y)
    (hu : UniqueDiffWithinAt 𝕜 u y) :
    fderivWithin 𝕜 (fun z : E => α z (fun a : Fin s => V a z)) u y Xy =
      fderivWithin 𝕜 α u y Xy (fun a : Fin s => V a y) +
        ∑ a : Fin s,
          α y (Function.update (fun b : Fin s => V b y) a
            (fderivWithin 𝕜 (V a) u y Xy)) := by
  have h := hα.hasFDerivWithinAt.continuousMultilinearMap_apply
    (fun a => (hV a).hasFDerivWithinAt)
  rw [h.fderivWithin hu]
  simp

end DifferentialGeometry.TensorLieDeriv
