/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.PointwiseLipschitz
import Mathlib.Order.Filter.ENNReal

/-! Postcomposition bounds for actual upper pointwise slopes. -/
noncomputable section
open Set Filter Metric
open scoped ENNReal NNReal Topology

/-- Lipschitz postcomposition bounds upper slopes without any regularity
assumption on the inner map; infinite slopes are retained. -/
theorem LipschitzWith.pointwiseLipschitz_comp_le
    {X Y Z : Type*} [MetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {ψ : Y → Z} {K : ℝ≥0} (hψ : LipschitzWith K ψ) (F : X → Y) (x : X) :
    pointwiseLipschitz (ψ ∘ F) x ≤ (K : ℝ≥0∞) * pointwiseLipschitz F x := by
  unfold pointwiseLipschitz
  rw [← ENNReal.limsup_const_mul_of_ne_top ENNReal.coe_ne_top]
  apply limsup_le_limsup (hu := by isBoundedDefault) (hv := by isBoundedDefault)
  apply Eventually.of_forall
  intro y
  have h := div_le_div_of_nonneg_right (hψ.dist_le_mul (F y) (F x)) (dist_nonneg : 0 ≤ dist y x)
  simpa only [Function.comp_apply, mul_div_assoc, ENNReal.ofReal_mul K.coe_nonneg,
    ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal h
