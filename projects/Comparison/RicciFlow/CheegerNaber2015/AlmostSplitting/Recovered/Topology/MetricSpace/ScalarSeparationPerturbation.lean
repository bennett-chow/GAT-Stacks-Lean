/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! Stability of scalar endpoint separation under perturbation and approximation. -/
open Set
open scoped NNReal
namespace Metric

/-- The deficit between distance and scalar separation is controlled after
moving endpoints and replacing a Lipschitz reference function. In particular,
a calibrated reference segment gives small deficit when both errors are small. -/
theorem scalar_separation_defect_le_of_lipschitzOnWith
    {X : Type*} [PseudoMetricSpace X] {f b : X → ℝ} {S : Set X} {K : ℝ≥0}
    (hb : LipschitzOnWith K b S) {p q p' q' : X}
    (hp : p ∈ S) (hq : q ∈ S) (hp' : p' ∈ S) (hq' : q' ∈ S) :
    dist p' q' - (f q' - f p') ≤ dist p q - (b q - b p) +
      (1 + (K : ℝ)) * (dist p p' + dist q q') +
        |f p' - b p'| + |f q' - b q'| := by
  have hd : dist p' q' - dist p q ≤ dist p p' + dist q q' := by
    have h := dist_dist_dist_le p q p' q'
    rw [Real.dist_eq, abs_sub_comm] at h
    exact (le_abs_self _).trans h
  have hp0 : b p' - b p ≤ (K : ℝ) * dist p p' := by
    have h := hb.dist_le_mul p' hp' p hp
    rw [Real.dist_eq, dist_comm p' p] at h
    exact (le_abs_self _).trans h
  have hq0 : b q - b q' ≤ (K : ℝ) * dist q q' :=
    (le_abs_self _).trans (hb.dist_le_mul q hq q' hq')
  have hfp : f p' - b p' ≤ |f p' - b p'| := le_abs_self _
  have hfq : b q' - f q' ≤ |f q' - b q'| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  nlinarith
end Metric
