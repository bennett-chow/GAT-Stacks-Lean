/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Support of a product measure
-/

open MeasureTheory Set Function TopologicalSpace Filter
open scoped ENNReal Topology

universe u

namespace MeasureTheory.Measure
/-- The support of a product measure is the product of the supports. -/
theorem support_prod
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν] :
    (μ.prod ν).support = μ.support ×ˢ ν.support := by
  ext p
  constructor
  · intro hp
    constructor
    · apply (mem_support_iff_forall p.1).mpr
      intro U hU
      have hpos := (mem_support_iff_forall p).mp hp (U ×ˢ univ)
        (mem_nhds_prod_iff.mpr ⟨U, hU, univ, univ_mem, subset_rfl⟩)
      rw [prod_prod] at hpos
      exact (ENNReal.mul_pos_iff.mp hpos).1
    · apply (mem_support_iff_forall p.2).mpr
      intro V hV
      have hpos := (mem_support_iff_forall p).mp hp (univ ×ˢ V)
        (mem_nhds_prod_iff.mpr ⟨univ, univ_mem, V, hV, subset_rfl⟩)
      rw [prod_prod] at hpos
      exact (ENNReal.mul_pos_iff.mp hpos).2
  · rintro ⟨hx, hy⟩
    apply (mem_support_iff_forall p).mpr
    intro W hW
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
    have hμ := (mem_support_iff_forall p.1).mp hx U hU
    have hν := (mem_support_iff_forall p.2).mp hy V hV
    have hprod : 0 < μ.prod ν (U ×ˢ V) := by
      rw [prod_prod]
      exact ENNReal.mul_pos hμ.ne' hν.ne'
    exact hprod.trans_le (measure_mono hUV)
end MeasureTheory.Measure
