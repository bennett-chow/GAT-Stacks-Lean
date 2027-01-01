/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairIsometry
/-! # Ambient null complements of almost-always pair isometries -/
open MeasureTheory ProbabilityTheory Set
universe u
namespace Bamler.MetricFlowPair.AEIsometry
variable {I J : Set ℝ} {P : MetricFlowPair.{u} I} {Q : MetricFlowPair.{u} J}
/-- The common isometry domain is conull in the first pair's ambient time set. -/
theorem null_ambient_left (φ : AEIsometry P Q) : volume (I \ φ.times) = 0 := by
  classical
  apply measure_mono_null (t := (I \ P.times) ∪ (P.times \ φ.times))
  · intro t ht
    by_cases hP : t ∈ P.times
    · exact Or.inr ⟨hP, ht.2⟩
    · exact Or.inl ⟨ht.1, hP⟩
  · exact measure_union_null P.null_compl φ.null_left
/-- The common isometry domain is conull in the second pair's ambient time set. -/
theorem null_ambient_right (φ : AEIsometry P Q) : volume (J \ φ.times) = 0 :=
  φ.symm.null_ambient_left
end Bamler.MetricFlowPair.AEIsometry
