/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Real

/-!
# Bounded backward weights from an actual closed time interval

Clamping the forward time at the initial face gives a continuous bounded
weight for all nonnegative backward times. On the original age interval this
is the original weight. No extension of its time regularity is assumed.
-/

set_option autoImplicit false
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Calculus
variable {X : Type*} [TopologicalSpace X] {s T : ℝ} {v : ℝ → X → ℝ}

/-- A continuous weight on a closed slab stays continuous after backward
reflection and clamping at its initial face. -/
theorem continuousOn_clamped_backward_weight (hs : s ≤ T)
    (hv : ContinuousOn (Function.uncurry v) (Icc s T ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × X => v (max s (T - q.1)) q.2) (Ici 0 ×ˢ univ) := by
  have hc : Continuous (fun q : ℝ × X => (max s (T - q.1), q.2)) :=
    (continuous_const.max (continuous_const.sub continuous_fst)).prodMk continuous_snd
  apply hv.comp hc.continuousOn
  intro q hq
  exact ⟨⟨le_max_left _ _, max_le hs (by linarith [show 0 ≤ q.1 from hq.1])⟩, hq.2⟩

/-- Compactness supplies one absolute bound for every clamped backward slice. -/
theorem bounded_clamped_backward_weight [CompactSpace X] (hs : s ≤ T)
    (hv : ContinuousOn (Function.uncurry v) (Icc s T ×ˢ univ)) :
    ∃ C ≥ 0, ∀ τ ≥ (0 : ℝ), ∀ x, |v (max s (T - τ)) x| ≤ C := by
  obtain ⟨C, hC⟩ := (show IsCompact (Icc s T ×ˢ (univ : Set X)) from
    isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn (f := Function.uncurry v) hv
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro τ hτ x
  exact (hC (max s (T - τ), x)
    ⟨⟨le_max_left _ _, max_le hs (by linarith)⟩, mem_univ x⟩).trans (le_max_left _ _)

end RicciFlow.Analysis.Calculus
