import Continuation.SignatureTwoFormCoordinates.Wedge
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic

/-! Equality of the original quotient-shuffle wedge and the current normalized paired wedge. -/

namespace ContinuousAlternatingMap

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {m n : ℕ}

/-- Both unalternated constructions evaluate the original bilinear pairing on the same slots. -/
theorem tensorProductMap_eq_wedgeWithUnalternated
    (α : E [⋀^Fin m]→L[ℝ] F) (β : E [⋀^Fin n]→L[ℝ] G)
    (μ : F →L[ℝ] G →L[ℝ] H) :
    (tensorProductMap α β μ).toMultilinearMap = wedgeWithUnalternated μ α β := by
  ext v
  simp only [ContinuousMultilinearMap.coe_coe, tensorProductMap_apply,
    wedgeWithUnalternated_apply, Function.comp_def]

private theorem pairing_continuous (μ : F →L[ℝ] G →L[ℝ] H) :
    Continuous (Function.uncurry fun x y ↦ μ x y) := by
  fun_prop

/-- The original quotient-shuffle wedge equals the current paired wedge in every degree.
Joint continuity follows from the original normed continuous bilinear pairing. -/
theorem wedgeProduct_eq_pairedWedge
    (α : E [⋀^Fin m]→L[ℝ] F) (β : E [⋀^Fin n]→L[ℝ] G)
    (μ : F →L[ℝ] G →L[ℝ] H) :
    wedgeProduct α β μ = pairedWedge μ (pairing_continuous μ) α β := by
  ext v
  rw [wedge_product_eq_alternatization, pairedWedge_apply,
    MultilinearMap.alternatization_apply]
  simp only [Nat.cast_mul, MultilinearMap.domDomCongr_apply,
    ContinuousMultilinearMap.coe_coe, tensorProductMap_apply, Function.comp_def]

end ContinuousAlternatingMap
