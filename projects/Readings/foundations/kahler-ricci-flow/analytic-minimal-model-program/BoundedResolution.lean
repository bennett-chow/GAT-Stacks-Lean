/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.BoundedContinuity
import RicciFlow.Analysis.Elliptic.LimitEquation

/-! # From a bounded extension to the regular solver data

In this version all estimates on compact carriers concern the regular
locus. Continuity on the compact space is obtained only after passing
the determinant equation to the limit and identifying the whole mass.
-/

open Filter Real Set
open scoped Topology ContDiff ComplexOrder

namespace MeasureTheory.RegularMassChart

variable {X Y I : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] {d : ℕ} {C : RegularMassChart X Y d}
  {D : I → LeviMean Y} {τ σ : Measure X} {u v : Y → ℝ} {h : ℝ}

omit [TopologicalSpace X] in
/-- It suffices to have an admissible bounded extension, the
regular limit data, the two volume identifications and the external
continuity theorem. In particular the regular mass identity is
required for a bounded extension before continuity is known. -/
theorem HasResolutionLimit.of_bounded_extension
    {P : Set (Y → ℝ)} {mass : (Y → ℝ) → Measure Y} {θ : Measure Y}
    (cont : HasPowerContinuity P mass θ) (adm : u ∈ P)
    (vol : HasHigherDensity (σ.map C.inclusion) θ)
    (mi : Measurable C.inclusion) (mu : Measurable u) (mv : Measurable v)
    {K : ℝ} (bound : ∀ y, u y - v y ≤ K) (hh : 0 < h)
    (null : ∀ᵐ y ∂mass u, y ∈ range C.inclusion)
    (volume : (mass u).restrict (range C.inclusion) =
      (τ.withDensity (fun x =>
        ENNReal.ofReal (C.spatialMatrix (u ∘ C.inclusion) x).topCoefficient)).map C.inclusion)
    {V : ℕ → Y → ℝ} {F : X → ℝ}
    (smooth : ∀ x, ContDiffAt ℝ ∞ ((u ∘ C.inclusion) ∘ C.chart x) 0)
    (tests : HasLocalMeanLimits D (range C.inclusion) V u) (mf : Measurable F)
    (ref : σ = τ.withDensity (fun x => ENNReal.ofReal (exp (F x))))
    (data : ∀ x, ∃ (G : ℕ → Matrix (Fin d) (Fin d) ℂ) (a b : ℕ → ℝ),
      Tendsto G atTop (𝓝 (C.spatialMatrix (u ∘ C.inclusion) x)) ∧
      Tendsto (fun j => V j (C.inclusion x)) atTop (𝓝 (u (C.inclusion x))) ∧
      Tendsto a atTop (𝓝 (v (C.inclusion x))) ∧ Tendsto b atTop (𝓝 (F x)) ∧
      ∀ᶠ j in atTop, (G j).PosSemidef ∧
        (G j).topCoefficient = exp (b j + (V j (C.inclusion x) - a j) / (2 * h))) :
    mass u = exponentialStep (σ.map C.inclusion) h v u ∧
      Continuous u ∧ C.HasResolutionLimit D τ σ h (v ∘ C.inclusion) (u ∘ C.inclusion) := by
  have equation : mass u = exponentialStep (σ.map C.inclusion) h v u := by
    refine exponentialStep_of_regular_coefficient mi mu mv mf ref volume null ?_
    intro x
    obtain ⟨G, a, b, metric, value, old, density, eq⟩ := data x
    exact (Matrix.posDef_of_volume_limit metric (eq.mono fun _ e => e.1)
      (density.add ((value.sub old).div_const (2 * h))) (eq.mono fun _ e => e.2)).2
  have cu := cont.at_step adm vol equation hh mu mv bound
  exact ⟨equation, cu, u, V, F, cu, rfl, smooth, tests, mf, ref, data⟩

end MeasureTheory.RegularMassChart
