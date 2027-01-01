import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Compact reindexing that keeps center, source vector, time and output
point distinct. The source is the actual norm unit ball and time includes zero. -/

noncomputable section
open Set
namespace IndexTheory.SpinCIndex.ProCompactSourceTimeConsumer

variable {P M F : Type*} [TopologicalSpace P] [TopologicalSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Adjoin the source unit ball and closed time interval to a compact
center/output range, without changing its center or output point. -/
def sourceTimeSet (T : Set (P × M)) : Set (((P × F) × ℝ) × M) :=
  (fun w : ((P × M) × F) × ℝ => (((w.1.1.1, w.1.2), w.2), w.1.1.2)) ''
    ((T ×ˢ Metric.closedBall (0 : F) 1) ×ˢ Icc (0 : ℝ) 1)

/-- The full parameter set is compact, including the time-zero endpoint. -/
theorem sourceTimeSet_isCompact {T : Set (P × M)} (hT : IsCompact T) :
    IsCompact (sourceTimeSet (F := F) T) := by
  apply ((hT.prod (isCompact_closedBall (0 : F) 1)).prod isCompact_Icc).image
  fun_prop

omit [TopologicalSpace P] [TopologicalSpace M] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- Exact membership retains all four variables and the original source norm. -/
theorem mem_sourceTimeSet {T : Set (P × M)} (z : ((P × F) × ℝ) × M) :
    z ∈ sourceTimeSet T ↔ (z.1.1.1, z.2) ∈ T ∧ ‖z.1.1.2‖ ≤ 1 ∧ z.1.2 ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rintro ⟨w, ⟨⟨hT, hF⟩, ht⟩, rfl⟩
    exact ⟨hT, by simpa only [Metric.mem_closedBall, dist_zero_right] using hF, ht⟩
  · rintro ⟨hT, hF, ht⟩
    exact ⟨(((z.1.1.1, z.2), z.1.1.2), z.1.2),
      ⟨⟨hT, by simpa only [Metric.mem_closedBall, dist_zero_right] using hF⟩, ht⟩, rfl⟩

#check @sourceTimeSet
#print sourceTimeSet
#print axioms sourceTimeSet
#check @sourceTimeSet_isCompact
#print axioms sourceTimeSet_isCompact
#check @mem_sourceTimeSet
#print axioms mem_sourceTimeSet

end IndexTheory.SpinCIndex.ProCompactSourceTimeConsumer
