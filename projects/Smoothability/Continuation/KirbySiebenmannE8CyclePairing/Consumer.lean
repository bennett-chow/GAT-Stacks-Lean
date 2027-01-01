import Continuation.KirbySiebenmannE8CyclePairing.All

/-! Evaluate distinct native Thom cohomology classes on one original geometric basis cycle. -/
noncomputable section
open Smoothability.EightPlumbing DifferentialGeometry.Topology IndexTheory.Donaldson TauCeti

example :
    Module.finrank ℤ (integralSingularHomology 2 Plumbing) = 8 ∧
    capEvaluation 2 (integralCoreClass 2) (coreCycleBasis 7) = 1 ∧
    capEvaluation 2 (integralCoreClass 7) (coreCycleBasis 7) = -2 ∧
    capEvaluation 2 (integralCoreClass 3) (coreCycleBasis 7) = 0 := by
  refine ⟨integralHomologyTwo_finrank, ?_, ?_, ?_⟩ <;> rw [coreCycleBasis_pairing] <;> decide
