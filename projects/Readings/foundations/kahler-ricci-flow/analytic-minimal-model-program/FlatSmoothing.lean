/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.LiftedSteps

/-! # Product regularization with a spatial prescribed-density problem -/

open AddCircle

namespace MeasureTheory

variable {X : Type*} {p h : ℝ} {ρ : Measure (AddCircle p × AddCircle p)}
  {u : ℕ → X × AddCircle p × AddCircle p → ℝ}

/-- The resolution is a product. The unknown on it can depend on
both variables. The separate spatial data refer only to the
prescribed reference. The same torus measure enters the determinant
formula and the lifted implicit equations. -/
def HasFlatSmoothing (u : ℕ → X × AddCircle p × AddCircle p → ℝ)
    (h : ℝ) (ρ : Measure (AddCircle p × AddCircle p)) : Prop :=
  ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : MeasurableSpace Z)
    (P : ℕ → Set (Z → ℝ)) (m : ℕ → (Z → ℝ) → Measure Z) (ν τ : ℕ → Measure Z)
    (n : ℕ) (C : ℕ → RegularMassChart Z Z n) (M : ℕ → ℝ)
    (Q : ℕ → Set (Z × AddCircle p × AddCircle p → ℝ))
    (q : ℕ → (Z × AddCircle p × AddCircle p → ℝ) → Measure (Z × AddCircle p × AddCircle p)),
    CompactSpace Z ∧ OpensMeasurableSpace Z ∧
    OpensMeasurableSpace (Z × AddCircle p × AddCircle p) ∧
    (∀ j, IsFiniteMeasure (ν j)) ∧ (∀ j, (ν j).IsOpenPosMeasure) ∧
    HasSpatialReference P m ν ∧ (∀ j, 0 < M j) ∧
    (∀ j, ∀ w ∈ P j, (C j).HasSpatialVolume (τ j) w (m j w)) ∧
    (∀ j, (C j).HasProductVolumes (τ j) ρ (M j) (Q j) (q j)) ∧
    HasLiftedSteps u h Q q (fun j => (ν j).prod ρ)

/-- The product zero-order estimate needs no additional Sobolev or
exponential integrability hypothesis on the higher-dimensional space. -/
theorem HasFlatSmoothing.bound [SFinite ρ] [ρ.IsOpenPosMeasure]
    (data : HasFlatSmoothing u h ρ) (hh : 0 < h) :
    ∃ B : ℝ, ∀ j x, |u j x| ≤ B := by
  obtain ⟨Z, _, _, P, m, ν, τ, n, C, M, Q, q, compact, op, op', fin, pos, ref,
    scale, spatial, product, steps⟩ := data
  obtain ⟨_, _, bounded⟩ := ref.bounded
  exact steps.bound (bounded.flat spatial product scale) hh

end MeasureTheory
