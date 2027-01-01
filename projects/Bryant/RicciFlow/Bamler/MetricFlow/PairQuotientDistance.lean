/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairIntrinsicIsometry
import RicciFlow.Bamler.MetricFlow.PairIntrinsicSelf
/-! # Intrinsic F-distance on almost-always isometry classes
Journal Lemma 5.10: the actual representative distance descends to the
existing quotient and is symmetric. Zero self-distance is also established.
The intrinsic triangle inequality and separation are separate theorems.
-/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
universe u
namespace Bamler.MetricFlowPair
variable {I J : Set ℝ} {P Q : MetricFlowPair.{u} I}
/-- Almost-always isometric pairs retaining J have zero intrinsic distance. -/
theorem IsAEIsometricOn.fDistance_eq_zero (h : P.IsAEIsometricOn Q J) :
    fDistance P Q J = 0 :=
  (h.fDistance_eq_left Q).trans (fDistance_self Q h.fullyDefined_right)
end Bamler.MetricFlowPair
namespace Bamler.MetricFlowPairSpace
variable {I J : Set ℝ}
/-- The intrinsic distance on actual J-retaining almost-always isometry classes. -/
noncomputable def fDistance (p q : MetricFlowPairSpace.{u} I J) : ℝ≥0∞ :=
  Quotient.liftOn₂ p q (fun P Q => MetricFlowPair.fDistance P.1 Q.1 J)
    (fun _ _ _ _ hP hQ => MetricFlowPair.IsAEIsometricOn.fDistance_eq hP hQ)
/-- The quotient distance equals the intrinsic distance of its representatives. -/
@[simp] theorem fDistance_ofPair (P Q : MetricFlowPair.{u} I)
    (hP : P.IsFullyDefinedOn J) (hQ : Q.IsFullyDefinedOn J) :
    fDistance (ofPair P hP) (ofPair Q hQ) = MetricFlowPair.fDistance P Q J := rfl
/-- Every quotient class has zero self-distance. -/
@[simp] theorem fDistance_self (p : MetricFlowPairSpace.{u} I J) : fDistance p p = 0 := by
  refine Quotient.inductionOn p ?_
  intro P
  exact MetricFlowPair.fDistance_self P.1 P.2
/-- The quotient distance is symmetric. -/
theorem fDistance_comm (p q : MetricFlowPairSpace.{u} I J) : fDistance p q = fDistance q p := by
  refine Quotient.inductionOn₂ p q ?_
  intro P Q
  exact MetricFlowPair.fDistance_comm P.1 Q.1 J
end Bamler.MetricFlowPairSpace
