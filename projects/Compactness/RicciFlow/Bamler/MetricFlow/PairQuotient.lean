/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairIsometry
/-! # The quotient space of metric flow pairs retaining specified times -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
universe u
namespace Bamler.MetricFlowPair
variable {I J K L : Set ℝ} {P : MetricFlowPair.{u} I}
  {Q : MetricFlowPair.{u} K} {R : MetricFlowPair.{u} L}
/-- Two pairs are equivalent while retaining J if a measure-preserving
almost-always flow isometry is defined at every time in J. -/
def IsAEIsometricOn (P : MetricFlowPair.{u} I) (Q : MetricFlowPair.{u} K)
    (J : Set ℝ) : Prop := ∃ φ : AEIsometry P Q, φ.IsFullyDefinedOn J
/-- A pair fully defined on J is equivalent to itself while retaining J. -/
theorem isAEIsometricOn_refl (hP : P.IsFullyDefinedOn J) : P.IsAEIsometricOn P J :=
  ⟨AEIsometry.refl P, hP⟩
/-- Invert an almost-always isometry without removing any retained time. -/
theorem IsAEIsometricOn.symm (h : P.IsAEIsometricOn Q J) : Q.IsAEIsometricOn P J := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.symm, hφ⟩
/-- Compose witnesses on their intersection, which still contains J. -/
theorem IsAEIsometricOn.trans (hPQ : P.IsAEIsometricOn Q J)
    (hQR : Q.IsAEIsometricOn R J) : P.IsAEIsometricOn R J := by
  obtain ⟨φ, hφ⟩ := hPQ
  obtain ⟨ψ, hψ⟩ := hQR
  exact ⟨φ.trans ψ, fun t ht => ⟨hφ ht, hψ ht⟩⟩
/-- Every retained time belongs to the first actual domain. -/
theorem IsAEIsometricOn.fullyDefined_left (h : P.IsAEIsometricOn Q J) :
    P.IsFullyDefinedOn J := by
  obtain ⟨φ, hφ⟩ := h
  exact hφ.trans φ.subset_left
/-- Every retained time belongs to the second actual domain. -/
theorem IsAEIsometricOn.fullyDefined_right (h : P.IsAEIsometricOn Q J) :
    Q.IsFullyDefinedOn J := h.symm.fullyDefined_left
/-- Retaining fewer specified times preserves equivalence. -/
theorem IsAEIsometricOn.mono (h : P.IsAEIsometricOn Q J) {S : Set ℝ} (hSJ : S ⊆ J) :
    P.IsAEIsometricOn Q S := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, hSJ.trans hφ⟩
/-- The equivalence relation on pairs fully defined on J (journal Definition5.2). -/
def isometrySetoid (I J : Set ℝ) :
    Setoid {P : MetricFlowPair.{u} I // P.IsFullyDefinedOn J} where
  r P Q := P.1.IsAEIsometricOn Q.1 J
  iseqv := ⟨fun P => isAEIsometricOn_refl P.2,
    fun h => h.symm, fun hPQ hQR => hPQ.trans hQR⟩
end Bamler.MetricFlowPair
namespace Bamler
/-- Metric flow pairs modulo measure-preserving almost-always isometry retaining J.
This is the source space F_I^J, in the universe of its actual slice carriers. -/
def MetricFlowPairSpace (I J : Set ℝ) : Type (u + 1) :=
  Quotient (MetricFlowPair.isometrySetoid.{u} I J)
namespace MetricFlowPairSpace
variable {I J : Set ℝ}
/-- The class of a pair fully defined on J. -/
def ofPair (P : MetricFlowPair.{u} I) (hP : P.IsFullyDefinedOn J) :
    MetricFlowPairSpace.{u} I J := Quotient.mk _ ⟨P, hP⟩
/-- Two representatives have equal classes exactly when an actual almost-always
measure-preserving isometry exists and is defined throughout J. -/
theorem ofPair_eq_iff (P Q : MetricFlowPair.{u} I)
    (hP : P.IsFullyDefinedOn J) (hQ : Q.IsFullyDefinedOn J) :
    ofPair P hP = ofPair Q hQ ↔ P.IsAEIsometricOn Q J := Quotient.eq
/-- Every class has an actual representative fully defined on J. -/
theorem exists_representative (q : MetricFlowPairSpace.{u} I J) :
    ∃ (P : MetricFlowPair.{u} I) (hP : P.IsFullyDefinedOn J), ofPair P hP = q := by
  refine Quotient.inductionOn q ?_
  intro P
  exact ⟨P.1, P.2, rfl⟩
end MetricFlowPairSpace
end Bamler
