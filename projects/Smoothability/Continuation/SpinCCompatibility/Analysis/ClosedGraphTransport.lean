import Continuation.SpinCCompatibility.Analysis.GraphNormTransport
import Continuation.SpinCCompatibility.Analysis.ClosedGraphControl

/-! # Closed product graphs under source and target equivalences -/
noncomputable section
open Topology
open scoped NNReal
namespace ContinuousLinearEquiv
variable {𝕜 X Y A B A' B' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup A] [NormedSpace 𝕜 A]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup A'] [NormedSpace 𝕜 A']
  [NormedAddCommGroup B'] [NormedSpace 𝕜 B']

/-- A proved joint source estimate and commuting maps give a closed graph on the target domain. -/
theorem isClosedEmbedding_prod_of_intertwining
    (U : X ≃L[𝕜] Y) (V : A ≃L[𝕜] A') (W : B ≃L[𝕜] B')
    (D : X →L[𝕜] A) (J : X →L[𝕜] B) (d : Y →L[𝕜] A') (j : Y →L[𝕜] B')
    (hD : ∀ x, d (U x) = V (D x)) (hJ : ∀ x, j (U x) = W (J x))
    (h : ∃ C : ℝ≥0, ∀ x, ‖x‖ ≤ (C : ℝ) * (‖D x‖ + ‖J x‖)) :
    IsClosedEmbedding (j.prod d) := by
  let P := W.prodCongr V
  have he : (j.prod d : Y → B' × A') = P ∘ (J.prod D) ∘ U.symm := by
    funext y
    apply Prod.ext
    · have h1 := hJ (U.symm y)
      simpa only [U.apply_symm_apply, Function.comp_apply,
        ContinuousLinearMap.prod_apply, prodCongr_apply, P] using h1
    · have h1 := hD (U.symm y)
      simpa only [U.apply_symm_apply, Function.comp_apply,
        ContinuousLinearMap.prod_apply, prodCongr_apply, P] using h1
  rw [he]
  exact P.toHomeomorph.isClosedEmbedding.comp
    ((ContinuousLinearMap.isClosedEmbedding_prod_of_exists_norm_le J D h).comp
      U.symm.toHomeomorph.isClosedEmbedding)

end ContinuousLinearEquiv
