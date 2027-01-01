/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.EndpointPole
import RicciFlow.Analysis.Elliptic.PrescribedTrace

/-! # Static comparison forms from the endpoint class -/

open Filter Set
open scoped Topology ContDiff ComplexOrder

namespace MeasureTheory.RegularMassChart

variable {X Y K : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace K] {n : ℕ} {C : RegularMassChart X Y n}
  {B : X → Matrix (Fin n) (Fin n) ℂ} {b : ℝ} {R g ψ : X → ℝ} {F D : ℝ × X → ℝ}
  {q : X → K} {M : ℝ}

/-- The prescribed solution, its initial condition in measure and
two potentials at the far end of the affine interval. -/
structure HasAffineStart (C : RegularMassChart X Y n)
    (B : X → Matrix (Fin n) (Fin n) ℂ) (b : ℝ) (R : X → ℝ)
    (q : X → K) (g : X → ℝ) (F D : ℝ × X → ℝ) (ψ : X → ℝ) (M : ℝ) : Prop where
  duration : 0 < b
  recenter : C.HasRecentering
  initial : ∀ x, (C.background x).PosSemidef
  last : ∀ x, ((C.atTime B b).background x).PosSemidef
  pole : (C.atTime B b).IsChartPole ψ
  regular : Complex.HasRegularTimes b F D
  equation : C.HasAffineEquation B b R F D
  positive : 0 ≤ M
  bound : ∀ s ∈ Ioo 0 b, ∀ x, |F (s, x)| ≤ M
  continuous : Continuous q
  values : ∃ f : K → ℝ, Continuous f ∧ g = f ∘ q
  trace : ∃ ρ : Measure X, IsFiniteMeasure ρ ∧ ρ.IsOpenPosMeasure ∧
    TendstoInMeasure ρ (fun t x => F (t, x)) (𝓝[>] 0) g ∧
    HasCorrectedMeans (𝓝[>] 0) q ρ (fun t _ x => F (t, x))
  reference : ∃ (w : X → ℝ) (d : ℝ), Continuous w ∧ (∀ x, |w x| ≤ M) ∧
    (∀ x, ContDiffAt ℝ ∞ (w ∘ C.chart x) 0) ∧
    (∀ x, ((C.atTime B b).spatialMatrix w x).PosDef) ∧
    ∀ x, d ≤ (C.atTime B b).volumeSpeed R w x

/-- The pole for the continuous comparison can depend on its starting
time. At a positive start a, use the factor a/b. -/
theorem HasAffineStart.measure (data : C.HasAffineStart B b R q g F D ψ M) :
    HasMeasureStart n q g b F D := by
  obtain ⟨ρ, fin, pos, tr, means⟩ := data.trace
  obtain ⟨w, d, cw, bound, sm, pw, lo⟩ := data.reference
  refine ⟨ρ, w, M, d, fin, pos, data.duration, data.positive, data.continuous, data.values,
    tr, means, cw, bound, data.bound, fun a ha => ?_⟩
  have hb := half_lt_self data.duration
  have ha' := ha.2.trans hb
  have pl := data.pole.scale data.initial data.last ha.1 (a := a) ⟨le_rfl, ha'.le⟩
  refine ⟨_, pl.continuous, pl.nonpos, pl.compact, fun t ht => ?_⟩
  exact data.equation.staticForms data.recenter ⟨ha.1, ha'⟩
    ⟨ha.1.trans ht.1, ht.2.trans_lt hb⟩ pl.smooth pl.positive sm pw lo

end MeasureTheory.RegularMassChart
