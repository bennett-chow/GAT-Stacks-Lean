import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Functional analysis behind the elliptic estimate route

These are analytic lemmas for actual bounded operators and actual compact maps.
They do not assert the geometric spinor estimate or construct a Dirac operator.
-/

namespace IndexTheory.Donaldson
open Set Filter Topology

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- A compact bounded operator which is bounded below has finite-dimensional domain. -/
theorem finiteDimensional_of_compact_antilipschitz (K : E →L[𝕜] G)
    (hK : IsCompactOperator K) {C : ℝ≥0} (hC : AntilipschitzWith C K) :
    FiniteDimensional 𝕜 E := by
  obtain ⟨S, hS, hKS⟩ := hK.image_closedBall_subset_compact 1
  have hp := (hC.isClosedEmbedding K.uniformContinuous).isCompact_preimage hS
  exact FiniteDimensional.of_isCompact_closedBall₀ 𝕜 zero_lt_one
    (hp.of_isClosed_subset Metric.isClosed_closedBall (fun x hx => hKS ⟨x, hx, rfl⟩))

/-- An estimate with a compact lower-order term gives an actual finite-dimensional kernel. -/
theorem finiteDimensional_ker_of_compact_estimate (T : E →L[𝕜] F) (K : E →L[𝕜] G)
    (hK : IsCompactOperator K) {C : ℝ≥0}
    (hest : ∀ x : E, ‖x‖ ≤ C * (‖T x‖ + ‖K x‖)) :
    FiniteDimensional 𝕜 T.ker := by
  let K0 : T.ker →L[𝕜] G := K.comp T.ker.subtypeL
  apply finiteDimensional_of_compact_antilipschitz K0 (hK.comp_clm T.ker.subtypeL)
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  have h := hest ((x : E) - y)
  have hzero : T ((x : E) - y) = 0 := by
    rw [map_sub, x.property, y.property, sub_self]
  simpa only [hzero, norm_zero, zero_add, dist_eq_norm, K0,
    ContinuousLinearMap.comp_apply, Submodule.coe_norm, Submodule.coe_sub,
    Submodule.subtypeL_apply, map_sub] using h

end IndexTheory.Donaldson
