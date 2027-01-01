/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Anchored Lipschitz families are compact in the uniform metric.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Filter Set
open scoped ENNReal NNReal BoundedContinuousFunction Topology

namespace BoundedContinuousFunction

/-- Anchored uniformly Lipschitz maps from a compact space into a proper metric
space form a compact family in the uniform metric. -/
theorem isCompact_setOf_lipschitzWith_apply_eq
    {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X] [MetricSpace Y] [ProperSpace Y]
    (K : ℝ≥0) (x₀ : X) (y₀ : Y) :
    IsCompact {f : X →ᵇ Y | LipschitzWith K f ∧ f x₀ = y₀} := by
  have hclosedLip : IsClosed {f : X →ᵇ Y | LipschitzWith K f} :=
    (isClosed_setOfPred_lipschitzWith (α := X) (β := Y) K).preimage
      (continuous_coe : Continuous (fun f : X →ᵇ Y => (f : X → Y)))
  have hclosedAnchor : IsClosed {f : X →ᵇ Y | f x₀ = y₀} :=
    isClosed_eq (lipschitz_eval_const x₀).continuous continuous_const
  apply arzela_ascoli₂ (Metric.closedBall y₀ (K * Metric.diam (univ : Set X)))
    (isCompact_closedBall _ _)
  · exact hclosedLip.inter hclosedAnchor
  · intro f x hf
    rw [Metric.mem_closedBall, ← hf.2]
    exact (hf.1.dist_le_mul x x₀).trans (mul_le_mul_of_nonneg_left
      (Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance)
        (mem_univ x) (mem_univ x₀)) K.coe_nonneg)
  · apply Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => K * r)
      (by simpa using tendsto_const_nhds.mul (tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0)))
    intro x y f
    exact f.2.1.dist_le_mul x y

end BoundedContinuousFunction
