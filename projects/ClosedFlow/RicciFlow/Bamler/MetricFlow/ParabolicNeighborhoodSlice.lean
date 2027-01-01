/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhood

/-! # Openness of actual P-star neighborhoods on each slice

The time bounds are constant on a fixed slice. Backward kernel transport
contracts distance, so the strict spatial bound is open even without assuming
finite moments. This is useful for measure-theoretic limit arguments.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal
universe u
namespace Bamler.MetricFlow

/-- The intersection of a P-star neighborhood with any actual time slice is
open in that slice's original metric. No time-interior or moment premise is
needed; empty time faces and zero spatial radius are included. -/
theorem isOpen_parabolicNeighborhood_slice {I : Set ℝ} (F : MetricFlow.{u} I)
    (x : F.SpaceTime) (A m p : ℝ≥0) (hb : (x.time : ℝ) - m ∈ I) (t : I) :
    IsOpen {y : F.Slice t |
      (⟨t, y⟩ : F.SpaceTime) ∈ F.parabolicNeighborhood x A m p hb} := by
  refine Metric.isOpen_iff.mpr ?_
  intro y hy
  obtain ⟨hyt, hupper, hcost⟩ := hy
  let b : I := ⟨(x.time : ℝ) - m, hb⟩
  let μ := F.kernelProbability b x.time (sub_le_self _ m.coe_nonneg) x.point
  let κ (w : F.Slice t) := F.kernelProbability b t hyt w
  change wassersteinOnePrimal μ (κ y) < (A : ℝ≥0∞) at hcost
  obtain ⟨e, he, hbudget⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hcost
  refine ⟨(e : ℝ), by exact_mod_cast he, ?_⟩
  intro z hz
  have hdist : edist y z ≤ (e : ℝ≥0∞) := by
    rw [edist_dist, dist_comm]
    exact (ENNReal.ofReal_le_ofReal hz.le).trans_eq ENNReal.ofReal_coe_nnreal
  refine ⟨hyt, hupper, ?_⟩
  change wassersteinOnePrimal μ (κ z) < (A : ℝ≥0∞)
  have hrow : wassersteinOnePrimal (κ y) (κ z) ≤ edist y z :=
    F.wassersteinOnePrimal_kernel_le_edist b t hyt y z
  exact (wassersteinOnePrimal_triangle μ (κ y) (κ z)).trans_lt
    ((add_le_add le_rfl (hrow.trans hdist)).trans_lt hbudget)

end Bamler.MetricFlow
