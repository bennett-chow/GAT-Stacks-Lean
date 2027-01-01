/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PublishedTangentGeometry
import RicciFlow.VolumeDichotomy.ClosedSingularCoverDimension
import RicciFlow.Bamler.MetricFlow.StarDimensionGeneral

/-! # Localizing strict-past coverings at the actual terminal pole -/
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Bamler Bamler.MetricFlow
open scoped Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {h : ℝ} (Q : MetricFlowPair.{u} (Iic h)) (full : Q.times = Iic h)

/-- The strict-past portion of the terminal P-star window with lower time
s. Both transport costs are computed at exactly s in the full common flow. -/
def closedPastPoleCoverWindow (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩)
    (s : Iio h) (A : ℝ≥0) :
    Set (closedLimitStrictPast Q full).SpaceTime :=
  {y | ∃ hsy : s ≤ y.time, wassersteinOnePrimal
    (Q.flow.kernelProbability ⟨s, full.ge (mem_Iic.mpr (mem_Iio.mp s.2).le)⟩
      ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩ s.2.le p)
    ((closedLimitStrictPast Q full).kernelProbability s y.time hsy y.point) < A}

/-- The upper time bound of a terminal P-star window is automatic for every
strict-past point. This identifies the explicit base-time formulation with
the native parabolic neighborhood, including its actual terminal row. -/
theorem mem_closedPastPoleCoverWindow_iff (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩)
    (s : Iio h) (A : ℝ≥0) (y : (closedLimitStrictPast Q full).SpaceTime) :
    let T : ℝ≥0 := ⟨h - s, sub_nonneg.mpr s.2.le⟩
    let hb : h - (T : ℝ) ∈ Q.times := by
      rw [full]; change h - (h - (s : ℝ)) ≤ h; linarith only [show (s : ℝ) < h from s.2]
    y ∈ closedPastPoleCoverWindow Q full p s A ↔
      (⟨⟨y.time, full.ge (mem_Iic.mpr (mem_Iio.mp y.time.2).le)⟩, y.point⟩ : Q.flow.SpaceTime) ∈
        Q.flow.parabolicNeighborhood ⟨⟨h, full.ge (mem_Iic.mpr le_rfl)⟩, p⟩ A T 0 hb := by
  intro T hb
  let tQ : Q.times := ⟨y.time, full.ge (mem_Iic.mpr (mem_Iio.mp y.time.2).le)⟩
  let TQ : Q.times := ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩
  let sQ : Q.times := ⟨s, full.ge (mem_Iic.mpr (mem_Iio.mp s.2).le)⟩
  have e : (⟨h - T, hb⟩ : Q.times) = sQ :=
    Subtype.ext (show h - (h - (s : ℝ)) = s from sub_sub_cancel h s)
  have hu : (tQ : ℝ) ≤ h + (0 : ℝ≥0) := by
    simpa only [NNReal.coe_zero, add_zero] using (mem_Iio.mp y.time.2).le
  have reduce (a : Q.times) (ha : a ≤ TQ) :
      (∃ hy : a ≤ tQ, (tQ : ℝ) ≤ h + (0 : ℝ≥0) ∧
        wassersteinOnePrimal (Q.flow.kernelProbability a TQ ha p)
          (Q.flow.kernelProbability a tQ hy y.point) < A) ↔
      ∃ hy : a ≤ tQ, wassersteinOnePrimal (Q.flow.kernelProbability a TQ ha p)
        (Q.flow.kernelProbability a tQ hy y.point) < A := by simp only [hu, true_and]
  change (∃ hy : sQ ≤ tQ, wassersteinOnePrimal (Q.flow.kernelProbability sQ TQ _ p)
    (Q.flow.kernelProbability sQ tQ hy y.point) < A) ↔ _
  trans (∃ hy : (⟨h - T, hb⟩ : Q.times) ≤ tQ,
    wassersteinOnePrimal (Q.flow.kernelProbability ⟨h - T, hb⟩ TQ (sub_le_self _ T.coe_nonneg) p)
      (Q.flow.kernelProbability ⟨h - T, hb⟩ tQ hy y.point) < A)
  · let U (a : Q.times) (ha : a ≤ TQ) := ∃ hy : a ≤ tQ,
      wassersteinOnePrimal (Q.flow.kernelProbability a TQ ha p)
        (Q.flow.kernelProbability a tQ hy y.point) < A
    have aux (a b : Q.times) (hab : a = b) (ha : a ≤ TQ) (hb' : b ≤ TQ) :
        U a ha ↔ U b hb' := by cases hab; rfl
    exact aux _ _ e.symm _ _
  · exact (reduce ⟨h - T, hb⟩ (sub_le_self _ T.coe_nonneg)).symm

/-- A single enlarged terminal-pole window contains a whole prescribed
strict-past neighborhood. H-concentration supplies finiteness of both rows'
first moments. The enlargement is independent of any covering scale. -/
theorem exists_closedPastPoleCoverWindow_of_neighborhood
    {H : ℝ≥0} (hH : Q.flow.IsHConcentrated H) (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩)
    (x : (closedLimitStrictPast Q full).SpaceTime) (A Tm Tp : ℝ≥0)
    (hb : (x.time : ℝ) - Tm ∈ Iio h) :
    ∃ B : ℝ≥0, (closedLimitStrictPast Q full).parabolicNeighborhood x A Tm Tp hb ⊆
      closedPastPoleCoverWindow Q full p ⟨(x.time : ℝ) - Tm, hb⟩ B := by
  let s : Iio h := ⟨(x.time : ℝ) - Tm, hb⟩
  let sQ : Q.times := ⟨s, full.ge (mem_Iic.mpr (mem_Iio.mp s.2).le)⟩
  let xQ : Q.times := ⟨x.time, full.ge (mem_Iic.mpr (mem_Iio.mp x.time.2).le)⟩
  let T : Q.times := ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩
  have hsx : sQ ≤ xQ := sub_le_self _ Tm.coe_nonneg
  have hst : sQ ≤ T := s.2.le
  let μ := Q.flow.kernelProbability sQ T hst p
  let ν := Q.flow.kernelProbability sQ xQ hsx x.point
  obtain ⟨w⟩ := Q.nonempty_slice sQ
  let δ := (Measure.dirac w).toProbabilityMeasure
  have hμ : wassersteinOnePrimal μ δ ≠ ⊤ := by
    rw [wassersteinOnePrimal_comm]
    change wassersteinOnePrimal (Measure.dirac w).toProbabilityMeasure μ ≠ ⊤
    rw [wassersteinOnePrimal_dirac]
    exact hH.hasFiniteKernelFirstMoments sQ T hst w p
  have hν : wassersteinOnePrimal δ ν ≠ ⊤ := by
    change wassersteinOnePrimal (Measure.dirac w).toProbabilityMeasure ν ≠ ⊤
    rw [wassersteinOnePrimal_dirac]
    exact hH.hasFiniteKernelFirstMoments sQ xQ hsx w x.point
  have he := (wassersteinOnePrimal_triangle μ δ ν).trans_lt (ENNReal.add_lt_top.mpr
    ⟨hμ.lt_top, hν.lt_top⟩)
  obtain ⟨R, hR, -⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp he
  refine ⟨R + A, ?_⟩
  rintro y ⟨hsy, _, hcost⟩
  refine ⟨hsy, ?_⟩
  let ξ := (closedLimitStrictPast Q full).kernelProbability s y.time hsy y.point
  change wassersteinOnePrimal μ ξ < ((R + A : ℝ≥0) : ℝ≥0∞)
  rw [ENNReal.coe_add]
  exact (wassersteinOnePrimal_triangle μ ν ξ).trans_lt (ENNReal.add_lt_add hR hcost)

end RicciFlow.VolumeDichotomy
