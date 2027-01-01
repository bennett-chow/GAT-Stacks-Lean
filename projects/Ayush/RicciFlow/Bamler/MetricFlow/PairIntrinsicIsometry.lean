/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ComparisonPairIsometry
import RicciFlow.Bamler.MetricFlow.PairIntrinsicSymmetry
import RicciFlow.Bamler.MetricFlow.PairQuotient
/-! # Almost-always isometry invariance of intrinsic F-distance
Journal Lemma 5.10: retaining the prescribed set J, transport actual
correspondences and comparisons with unchanged radius in both directions.
-/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
universe u
noncomputable section
namespace Bamler.MetricFlowPair
variable {I J : Set ℝ} {P Q R S : MetricFlowPair.{u} I}
private theorem fDistance_left_le (φ : AEIsometry P Q) (hφ : φ.IsFullyDefinedOn J)
    (R : MetricFlowPair.{u} I) : fDistance Q R J ≤ fDistance P R J := by
  apply le_fDistance
  intro C _hC
  exact MetricFlow.Correspondence.le_fDistanceWithin (fun _ B =>
    fDistance_le_of_comparison Q R J (C.transportLeft φ)
      (C.transportLeftComparison φ hφ B))

/-- A J-retaining almost-always pair isometry preserves intrinsic distance in the first slot. -/
theorem AEIsometry.fDistance_eq_left (φ : AEIsometry P Q) (hφ : φ.IsFullyDefinedOn J)
    (R : MetricFlowPair.{u} I) : fDistance P R J = fDistance Q R J :=
  le_antisymm (fDistance_left_le φ.symm hφ R) (fDistance_left_le φ hφ R)

/-- A J-retaining almost-always pair isometry preserves intrinsic distance in the second slot. -/
theorem AEIsometry.fDistance_eq_right (φ : AEIsometry P Q) (hφ : φ.IsFullyDefinedOn J)
    (R : MetricFlowPair.{u} I) : fDistance R P J = fDistance R Q J :=
  (fDistance_comm R P J).trans ((φ.fDistance_eq_left hφ R).trans (fDistance_comm Q R J))

/-- Equivalent representatives have equal intrinsic distances in the first slot. -/
theorem IsAEIsometricOn.fDistance_eq_left (h : P.IsAEIsometricOn Q J)
    (R : MetricFlowPair.{u} I) : fDistance P R J = fDistance Q R J := by
  obtain ⟨φ, hφ⟩ := h
  exact φ.fDistance_eq_left hφ R

/-- Equivalent representatives have equal intrinsic distances in the second slot. -/
theorem IsAEIsometricOn.fDistance_eq_right (h : P.IsAEIsometricOn Q J)
    (R : MetricFlowPair.{u} I) : fDistance R P J = fDistance R Q J := by
  obtain ⟨φ, hφ⟩ := h
  exact φ.fDistance_eq_right hφ R

/-- Intrinsic distance is independent of both almost-always isometry representatives. -/
theorem IsAEIsometricOn.fDistance_eq (hPQ : P.IsAEIsometricOn Q J)
    (hRS : R.IsAEIsometricOn S J) : fDistance P R J = fDistance Q S J :=
  (hPQ.fDistance_eq_left R).trans (hRS.fDistance_eq_right Q)
end Bamler.MetricFlowPair
