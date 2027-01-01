import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanRegularity.LimitChart

/-! Positive harmonic radius on a proper metric limit with a Hölder harmonic chart. -/
noncomputable section
open Metric Set
open scoped ENNReal
namespace DifferentialGeometry.HarmonicRadius
variable {n : ℕ} {X : Type*} [MetricSpace X] {x : X}

/-- Actual radii of Euclidean coordinate balls around zero mapped into the ambient
metric neighborhood. The harmonic metric chart includes the two suprema of (2.10). -/
def HasHolderHarmonicChartRadius (n : ℕ) (x : X) (r : ℝ) : Prop :=
  0 < r ∧ ∃ J : HolderHarmonicMetricChart n x,
    ball (0 : Coordinates n) r ⊆ (J.chart.source : Set (Coordinates n))

/-- Uncapped supremum of the radii of these genuine harmonic coordinate disks. -/
def holderHarmonicRadius (n : ℕ) (x : X) : ℝ≥0∞ :=
  ⨆ r : {s : ℝ // HasHolderHarmonicChartRadius n x s}, ENNReal.ofReal r.val

theorem holderHarmonicRadius_pos_iff :
    0 < holderHarmonicRadius n x ↔ Nonempty (HolderHarmonicMetricChart n x) := by
  constructor
  · intro h
    by_contra hnone
    have hzero : holderHarmonicRadius n x = 0 := le_antisymm (iSup_le fun s => by
      obtain ⟨J, _⟩ := s.property.2; exact (hnone ⟨J⟩).elim) zero_le
    exact h.ne' hzero
  · rintro ⟨J⟩
    obtain ⟨s, hs, hB⟩ := Metric.isOpen_iff.mp J.chart.source.isOpen _ J.chart.zero_mem
    exact (ENNReal.ofReal_pos.mpr hs).trans_le
      (le_iSup (fun r : {s : ℝ // HasHolderHarmonicChartRadius n x s} => ENNReal.ofReal r.val)
        ⟨s, hs, J, hB⟩)

end DifferentialGeometry.HarmonicRadius
