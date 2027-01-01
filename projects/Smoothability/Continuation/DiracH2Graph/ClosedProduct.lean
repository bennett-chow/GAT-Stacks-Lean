import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Tactic.Ring

/-! A bounded-below product of continuous linear maps from a complete space has closed image. -/
noncomputable section
open Topology
namespace Smoothability.DiracH2Graph
variable {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [Module 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [Module 𝕜 Y]
  [NormedAddCommGroup Z] [Module 𝕜 Z]

/-- The sum-norm lower estimate makes the actual product map a closed embedding. -/
theorem isClosedEmbedding_prod_of_norm_le
    (j : X →L[𝕜] Y) (D : X →L[𝕜] Z)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ u, ‖u‖ ≤ C * (‖j u‖ + ‖D u‖)) :
    IsClosedEmbedding (j.prod D) := by
  have hanti : AntilipschitzWith ⟨2 * C, mul_nonneg zero_le_two hC⟩ (j.prod D) :=
    AddMonoidHomClass.antilipschitz_of_bound (j.prod D) fun u => by
      change ‖u‖ ≤ (2 * C) * ‖(j.prod D) u‖
      have hfst : ‖j u‖ ≤ ‖(j.prod D) u‖ := norm_fst_le ((j.prod D) u)
      have hsnd : ‖D u‖ ≤ ‖(j.prod D) u‖ := norm_snd_le ((j.prod D) u)
      calc
        ‖u‖ ≤ C * (‖j u‖ + ‖D u‖) := hbound u
        _ ≤ C * (‖(j.prod D) u‖ + ‖(j.prod D) u‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hfst hsnd) hC
        _ = (2 * C) * ‖(j.prod D) u‖ := by ring
  exact hanti.isClosedEmbedding (j.prod D).uniformContinuous

/-- Existential lower bounds also suffice without choosing constants at geometric call sites. -/
theorem isClosedEmbedding_prod_of_exists_norm_le
    (j : X →L[𝕜] Y) (D : X →L[𝕜] Z)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖u‖ ≤ C * (‖j u‖ + ‖D u‖)) :
    IsClosedEmbedding (j.prod D) := by
  obtain ⟨C, hC, hbound⟩ := hbound
  exact isClosedEmbedding_prod_of_norm_le j D hC hbound

end Smoothability.DiracH2Graph
