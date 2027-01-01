import Continuation.KirbySiebenmannAlexanderScale.All
import IndexTheory.Donaldson.Model4

/-! Both endpoints act on the same actual four-dimensional fiber. -/
noncomputable section
open Smoothability Smoothability.TopologicalHomeomorphismFamily Smoothability.AlexanderScale
open IndexTheory.Donaldson

example {P : Type} [TopologicalSpace P] (g : TopologicalHomeomorphismFamily P Model4)
    {C : ℝ} (h : ∀ p x, ‖g.fiberHomeomorph p x - x‖ ≤ C) (p : P) (x : Model4) :
    (alexanderFamily g h).fiberHomeomorph (p, 0) x = x ∧
      (alexanderFamily g h).fiberHomeomorph (p, 1) x = g.fiberHomeomorph p x :=
  ⟨scaled_zero _ _ _, scaled_one _ _ _⟩
