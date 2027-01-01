/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairIsometry
/-! # Conull actual-time restriction with the same ambient domain -/
universe u v w
open Set MeasureTheory Filter
open scoped ENNReal Topology
open Set MeasureTheory
namespace Bamler.MetricFlowPair
variable {I G : Set ℝ}
/-- Restrict only the actual time domain to a conull subset, preserving the SAME
ambient time set, original slices, all surviving kernels and distinguished probabilities. -/
noncomputable def conullRestrict (P : MetricFlowPair.{u} I) (hG : G ⊆ P.times)
    (hnull : volume (I \ G) = 0) : MetricFlowPair.{u} I where
  times := G
  subset := hG.trans P.subset
  null_compl := hnull
  flow := P.flow.restrict hG
  conjugate := P.conjugate.restrict _ hG
  fullSupport t := P.fullSupport ⟨t, hG t.2⟩
/-- The actual identity on every surviving slice identifies a pair with its
conull time restriction, preserving every ordered kernel and distinguished measure. -/
noncomputable def conullRestrictIsometry (P : MetricFlowPair.{u} I) (hG : G ⊆ P.times)
    (hnull : volume (I \ G) = 0) : AEIsometry P (P.conullRestrict hG hnull) where
  times := G
  subset_left := hG
  subset_right := Subset.rfl
  null_left := measure_mono_null (sdiff_subset_sdiff_left P.subset) hnull
  null_right := by
    change volume (G \ G) = 0
    simp
  iso :=
    { slice := fun _ => IsometryEquiv.refl _
      map_kernel := fun s t hst x => by
        change ((P.flow.kernel ⟨s, hG s.2⟩ ⟨t, hG t.2⟩ hst x).map id) = _
        rw [Measure.map_id]
        rfl }
  map_probability t := by
    change (P.conjugate.probability ⟨t, hG t.2⟩ : Measure (P.flow.Slice ⟨t, hG t.2⟩)).map id = _
    rw [Measure.map_id]
    rfl
end Bamler.MetricFlowPair
