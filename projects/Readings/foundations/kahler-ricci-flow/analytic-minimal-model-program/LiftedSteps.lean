/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.FlatReference

/-! # Comparison on the compact resolution and restriction to regular points -/

open Real Set

namespace MeasureTheory

variable {X S : Type*} [MeasurableSpace S] [TopologicalSpace S]
  {u : ℕ → X → ℝ} {h W R : ℝ} {P : ℕ → Set (S → ℝ)}
  {m : ℕ → (S → ℝ) → Measure S} {ν : ℕ → Measure S}

/-- At each smoothing use a class closed under maxima and constants.
Only the reference needs to belong to the smaller class P. The
approximating equation is imposed on the entire resolution. -/
def HasLiftedSteps (u : ℕ → X → ℝ) (h : ℝ)
    (P : ℕ → Set (S → ℝ)) (m : ℕ → (S → ℝ) → Measure S) (ν : ℕ → Measure S) : Prop :=
  ∃ (lift : X → S) (L : ℝ), ∀ j, ∃ (Q : Set (S → ℝ)) (v w : S → ℝ),
    P j ⊆ Q ∧ IsLocalFixedMass Q (m j) ∧ Measurable v ∧ (∀ x, |v x| ≤ L) ∧
    SolvesExponentialStep Q (m j) (ν j) h v w ∧ u j = w ∘ lift

/-- No bound on the unknowns on the exceptional set is needed to
make the comparison. It produces one bound at all regular points. -/
theorem HasLiftedSteps.bound [OpensMeasurableSpace S] [∀ j, (ν j).IsOpenPosMeasure]
    (steps : HasLiftedSteps u h P m ν) (ref : HasBoundedReference P m ν W R)
    (hh : 0 < h) : ∃ B : ℝ, ∀ j x, |u j x| ≤ B := by
  obtain ⟨lift, L, nodes⟩ := steps
  choose Q v w sub mass mv size solve eq using nodes
  have bound := ref.estimate sub mass hh mv size solve
  exact ⟨_, fun j x => by rw [eq j]; exact bound j (lift x)⟩

/-- The initial comparison inputs for the spatial resolution.
The smooth densities, fixed-step solutions and energy data are
required. A uniform bound on the solutions is a conclusion. -/
def HasSpatialSmoothing (u : ℕ → X → ℝ) (h : ℝ) : Prop :=
  ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : MeasurableSpace Z)
    (P : ℕ → Set (Z → ℝ)) (m : ℕ → (Z → ℝ) → Measure Z) (ν : ℕ → Measure Z),
    CompactSpace Z ∧ OpensMeasurableSpace Z ∧ (∀ j, IsFiniteMeasure (ν j)) ∧
    (∀ j, (ν j).IsOpenPosMeasure) ∧ HasSpatialReference P m ν ∧ HasLiftedSteps u h P m ν

/-- The spatial zero-order estimate. -/
theorem HasSpatialSmoothing.bound (data : HasSpatialSmoothing u h) (hh : 0 < h) :
    ∃ B : ℝ, ∀ j x, |u j x| ≤ B := by
  obtain ⟨Z, _, _, P, m, ν, compact, op, fin, pos, ref, steps⟩ := data
  obtain ⟨_, _, bounded⟩ := ref.bounded
  exact steps.bound bounded hh

end MeasureTheory
