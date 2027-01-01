/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceComparison
/-! # The extended distance within a correspondence
The value may be infinite. Every strict upper bound yields actual comparison
data; the empty set of admissible comparisons gives infinity.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set
open scoped ENNReal
universe u v w
noncomputable section
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)}
  {A : Set ℝ}
/-- The extended infimum over positive radii of actual admissible comparisons.
Specialization to full-support metric flow pairs is journal Definition5.5. -/
def fDistanceWithin (C : Correspondence.{u, v} F A) (i j : ι)
    (μ : (F i).ConjugateHeatFlow) (ν : (F j).ConjugateHeatFlow) (J : Set ℝ) : ℝ≥0∞ :=
  ⨅ (r : ℝ) (_ : Nonempty (C.AdmissibleComparison i j μ ν J r)), ENNReal.ofReal r
variable {C : Correspondence.{u, v} F A} {i j : ι}
  {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {J K : Set ℝ}
/-- Each actual comparison bounds the within-correspondence distance. -/
theorem fDistanceWithin_le_of_comparison {r : ℝ}
    (D : C.AdmissibleComparison i j μ ν J r) :
    C.fDistanceWithin i j μ ν J ≤ ENNReal.ofReal r :=
  iInf_le_of_le r (iInf_le _ ⟨D⟩)
/-- A lower bound on all actual comparison radii bounds their infimum. -/
theorem le_fDistanceWithin {δ : ℝ≥0∞}
    (h : ∀ (r : ℝ), C.AdmissibleComparison i j μ ν J r → δ ≤ ENNReal.ofReal r) :
    δ ≤ C.fDistanceWithin i j μ ν J :=
  le_iInf (fun r => le_iInf (fun ⟨D⟩ => h r D))
/-- A strict upper threshold contains an actual comparison radius exactly when
it lies above the distance. No attainment of the infimum is asserted. -/
theorem fDistanceWithin_lt_iff {δ : ℝ≥0∞} :
    C.fDistanceWithin i j μ ν J < δ ↔
      ∃ (r : ℝ), Nonempty (C.AdmissibleComparison i j μ ν J r) ∧ ENNReal.ofReal r < δ := by
  simp only [fDistanceWithin, iInf_lt_iff]
  constructor
  · rintro ⟨r, hD, h⟩
    exact ⟨r, hD, h⟩
  · rintro ⟨r, hD, h⟩
    exact ⟨r, hD, h⟩
/-- The distance is finite exactly when some actual admissible comparison exists. -/
theorem fDistanceWithin_lt_top_iff :
    C.fDistanceWithin i j μ ν J < ⊤ ↔
      ∃ r : ℝ, Nonempty (C.AdmissibleComparison i j μ ν J r) := by
  simp only [fDistanceWithin_lt_iff, ENNReal.ofReal_lt_top, and_true]
/-- The distance is infinite exactly when every positive-radius comparison type is empty. -/
theorem fDistanceWithin_eq_top_iff :
    C.fDistanceWithin i j μ ν J = ⊤ ↔
      ∀ r : ℝ, IsEmpty (C.AdmissibleComparison i j μ ν J r) := by
  rw [← not_lt_top_iff, fDistanceWithin_lt_top_iff]
  simp only [not_exists, not_nonempty_iff]
/-- Retaining fewer specified times can only decrease the distance. -/
theorem fDistanceWithin_mono_retained (h : K ⊆ J) :
    C.fDistanceWithin i j μ ν K ≤ C.fDistanceWithin i j μ ν J :=
  le_fDistanceWithin (fun _ D => fDistanceWithin_le_of_comparison (D.monoRetained h))
end Bamler.MetricFlow.Correspondence
