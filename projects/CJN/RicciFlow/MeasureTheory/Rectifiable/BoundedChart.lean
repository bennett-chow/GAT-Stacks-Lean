/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Rectifiable.Basic
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! Bounded bi-Lipschitz Euclidean charts have finite Hausdorff measure. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace Metric
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {k : ℕ} {S : Set X}

/-- Finiteness follows from the actual chart and bounded domain, even without
assuming ambient measurability of the domain. -/
theorem HasEuclideanChart.measure_ne_top_of_isBounded (h : HasEuclideanChart k S)
    (hS : Bornology.IsBounded S) : μH[(k : ℝ)] S ≠ ⊤ := by
  obtain ⟨f, K, L, hf, hf'⟩ := h
  have hsub : Bornology.IsBounded (univ : Set S) := by
    simpa using (isometry_subtype_coe : Isometry (Subtype.val : S → X)).antilipschitzWith
      |>.isBounded_preimage hS
  have himage := hf.isBounded_image hsub
  have hfin : μH[(k : ℝ)] (f '' univ) < ⊤ := by
    simpa using himage.measure_lt_top
      (μ := μH[Module.finrank ℝ (EuclideanSpace ℝ (Fin k))])
  have hle := hf'.le_hausdorffMeasure_image (Nat.cast_nonneg k : (0 : ℝ) ≤ k) univ
  have hdom : μH[(k : ℝ)] (univ : Set S) < ⊤ := by
    apply hle.trans_lt
    rw [ENNReal.rpow_natCast]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hfin
  have heq := (isometry_subtype_coe : Isometry (Subtype.val : S → X)).hausdorffMeasure_image
    (Or.inl (Nat.cast_nonneg k : (0 : ℝ) ≤ k)) univ
  simpa only [image_univ, Subtype.range_coe] using (heq.trans_lt hdom).ne

end Metric
