/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentBasedIsometry

/-! # The normalized original based pair is the literal interior tangent family -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
private def closedNormalizedRestrictAllTimes {I J : Set ℝ}
    (P : MetricFlowPair.{u} I) (hJI : J ⊆ I) (hactual : P.times ⊆ J) :
    AEIsometry P (P.restrict hJI) where
  times := P.times
  subset_left := Subset.rfl
  subset_right := fun _ ht => ⟨hactual ht,ht⟩
  null_left := by simp
  null_right := by
    have he : (P.restrict hJI).times \ P.times = ∅ :=
      Set.sdiff_eq_empty.mpr inter_subset_right
    exact (congrArg volume he).trans (measure_empty)
  iso := {
    slice := fun _ => IsometryEquiv.refl _
    map_kernel := by
      intro s t hst x
      change (P.flow.kernel _ _ _ x).map id = _
      exact Measure.map_id }
  map_probability t := by
    change (P.conjugate.probability _).toMeasure.map id = _
    exact Measure.map_id

private theorem closedNormalizedShiftRestrictEq {I J : Set ℝ}
    (P : MetricFlowPair.{u} I) (c : ℝ≥0) [NeZero c] {a b : ℝ} (hab : a = b)
    (ha : J ⊆ parabolicTimes I c a) (hb : J ⊆ parabolicTimes I c b) :
    (P.parabolicRescale c a).restrict ha = (P.parabolicRescale c b).restrict hb := by
  subst b
  rfl

variable {h b : ℝ} (Q : MetricFlowPair.{u} (Iic h)) (full : Q.times = Iic h) (hb : b < h)
  (z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩)
  (c : ℝ≥0) [NeZero c]

/-- This target is precisely the normalizedPastPair used by the closed
source presentation producer. Only a null terminal slice is absent; all
negative-time transition and distinguished rows are exactly identified. -/
def closedInteriorNormalizedPastPairIsometry :
    AEIsometry (closedInteriorTangentFamily Q full hb z c)
      (normalizedPastPair Q (closedInteriorBasedPole Q full hb z) z c) := by
  let A := closedInteriorBasedPairIsometry Q full hb z c
  let R := closedOriginalTangentFamily Q full hb z c
  let S := Q.pointedPast (closedInteriorBasedPole Q full hb z) z
  have hclock : (closedInteriorBasedPole Q full hb z : ℝ) = b := by
    simp only [closedInteriorBasedPole,closedLimitInteriorPole,add_zero]
  have hshift : -((c : ℝ)^2*(closedInteriorBasedPole Q full hb z : ℝ)) =
      -((c : ℝ)^2*b) := congrArg (fun v : ℝ => -((c : ℝ)^2*v)) hclock
  let hJ₂ := normalizedPastDomain_subset Q (closedInteriorBasedPole Q full hb z) c
  have hJ₁ : Iic (0 : ℝ) ⊆
      parabolicTimes (Iic h ∩ Iic (closedInteriorBasedPole Q full hb z : ℝ))
        c (-((c : ℝ)^2*b)) := by
    rw [← hshift]
    exact hJ₂
  have hNorm : normalizedPastPair Q (closedInteriorBasedPole Q full hb z) z c =
      R.restrict hJ₁ := by
    exact closedNormalizedShiftRestrictEq S c hshift hJ₂ hJ₁
  have hactual : R.times ⊆ Iic (0 : ℝ) := by
    intro t ht
    exact ((closedOriginalTangentFamily_mem_times Q full hb z c).mp ht).le
  exact hNorm.symm ▸ A.trans (closedNormalizedRestrictAllTimes R hJ₁ hactual)

end RicciFlow.VolumeDichotomy
