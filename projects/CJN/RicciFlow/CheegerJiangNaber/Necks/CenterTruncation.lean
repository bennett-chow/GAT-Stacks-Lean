/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! Compact interior truncations of the zero-radius centers and their finite
mass from local finiteness. Ambient compactness of the full center set is not
assumed or inferred from relative closedness. -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace CheegerJiangNaber.NeckGeometry
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}

theorem compact_zeroCenters_inter_closedBall (N : NeckGeometry n k δ η p)
    {R : ℝ} (hR : R < 2) :
    IsCompact (zeroRadiusCenters N.centers N.radius ∩ closedBall p R) := by
  obtain ⟨F, hF, heq⟩ := N.closed_zeroRadiusCenters_in_ball.image_val
  have hs : zeroRadiusCenters N.centers N.radius ⊆ ball p 2 := by
    rintro x ⟨y, _, rfl⟩
    exact N.centers_subset y.property
  have hi : (Subtype.val : ball p 2 → X) ''
      ((Subtype.val : ball p 2 → X) ⁻¹' zeroRadiusCenters N.centers N.radius) =
      zeroRadiusCenters N.centers N.radius := by
    apply image_preimage_eq_of_subset
    simpa only [Subtype.range_coe] using hs
  rw [hi] at heq
  rw [heq, inter_assoc, inter_eq_right.mpr (closedBall_subset_ball hR)]
  exact (isCompact_closedBall p R).inter_left hF

/-- Finite mass in some ball around each zero-radius center suffices on every
compact interior truncation. No uniform radius or global finite-mass hypothesis
is needed. -/
theorem measure_zeroCenters_inter_closedBall_ne_top_of_local
    (N : NeckGeometry n k δ η p) (μ : Measure X) {R : ℝ} (hR : R < 2)
    (hloc : ∀ x ∈ zeroRadiusCenters N.centers N.radius,
      ∃ r : ℝ, 0 < r ∧ μ (ball x r) ≠ ⊤) :
    μ (zeroRadiusCenters N.centers N.radius ∩ closedBall p R) ≠ ⊤ := by
  apply ne_of_lt
  apply (N.compact_zeroCenters_inter_closedBall hR).measure_lt_top_of_nhdsWithin
  intro x hx
  obtain ⟨r, hr, hμ⟩ := hloc x hx.1
  exact ⟨ball x r, nhdsWithin_le_nhds (ball_mem_nhds x hr), hμ.lt_top⟩

end CheegerJiangNaber.NeckGeometry
