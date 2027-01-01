import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.MetricSpace.Antilipschitz

/-! # A pair of bounded operators with a joint lower bound has closed graph image -/

namespace ContinuousLinearMap
open Set Topology
open scoped NNReal
variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- A lower bound for a pair of operators identifies the source with a closed subspace
of their actual product codomain. No compactness or surjectivity assumption is needed. -/
private theorem isClosedEmbedding_prod_of_norm_le (j : E →L[𝕜] F) (d : E →L[𝕜] G)
    (C : ℝ≥0) (h : ∀ x, ‖x‖ ≤ (C : ℝ) * (‖d x‖ + ‖j x‖)) :
    IsClosedEmbedding (j.prod d) := by
  have hp : AntilipschitzWith (2 * C) (j.prod d) := (j.prod d).antilipschitz_of_bound (by
    intro x
    have hj : ‖j x‖ ≤ ‖(j.prod d) x‖ := le_max_left _ _
    have hd : ‖d x‖ ≤ ‖(j.prod d) x‖ := le_max_right _ _
    have hx := h x
    change ‖x‖ ≤ (2 * (C : ℝ)) * ‖(j.prod d) x‖
    nlinarith [mul_le_mul_of_nonneg_left hj C.coe_nonneg,
      mul_le_mul_of_nonneg_left hd C.coe_nonneg])
  exact hp.isClosedEmbedding (j.prod d).uniformContinuous

/-- Existential lower bounds suffice for the same closed product image. -/
theorem isClosedEmbedding_prod_of_exists_norm_le (j : E →L[𝕜] F) (d : E →L[𝕜] G)
    (h : ∃ C : ℝ≥0, ∀ x, ‖x‖ ≤ (C : ℝ) * (‖d x‖ + ‖j x‖)) :
    IsClosedEmbedding (j.prod d) := by
  obtain ⟨C, hC⟩ := h
  exact isClosedEmbedding_prod_of_norm_le j d C hC

end ContinuousLinearMap
