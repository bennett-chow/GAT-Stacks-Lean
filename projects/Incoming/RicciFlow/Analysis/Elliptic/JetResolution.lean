/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.RegularJetPatch
import RicciFlow.Analysis.Elliptic.BoundedResolution

/-! # From local interior estimates to the bounded resolution limit

One family of patches serves both the mean inequalities and the
determinant equations. Neither convergence of the matrices nor
uniform convergence on the carriers is a hypothesis here.
-/

open Filter Real Set
open scoped Topology ContDiff ComplexOrder

namespace MeasureTheory.RegularMassChart

variable {X Y I : Type*} [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] {d : ℕ} {C : RegularMassChart X Y d}
  {D : I → LeviMean Y} {τ σ : Measure X} {u v : Y → ℝ} {h : ℝ}
  {V : ℕ → Y → ℝ} {F : X → ℝ} {L : X → Set (Fin d → ℂ)}

/-- The approximating mean inequalities on the chosen patches.
The same positive margin works for all tests inside one image,
but the index in the eventual assertion can depend on the test. -/
def HasPatchMargins (C : RegularMassChart X Y d) (D : I → LeviMean Y)
    (L : X → Set (Fin d → ℂ)) (V : ℕ → Y → ℝ) : Prop :=
  ∀ x, ∃ c : ℝ, 0 < c ∧ ∀ i, (D i).carrier ⊆ (C.inclusion ∘ C.chart x) '' L x →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ContinuousOn (V j) (D i).carrier ∧
      V j (D i).center + c * (D i).scale ≤
        (∫ y, V j y ∂(D i).μ) + (D i).background + ε

omit [MeasurableSpace X] in
/-- The carrier convergence in the earlier criterion follows from
the same estimates that identify the metric. -/
theorem HasPatchMargins.tests (m : C.HasPatchMargins D L V)
    (p : ∀ x, C.IsJetPatch x V u (L x)) :
    HasLocalMeanLimits D (range C.inclusion) V u := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨c, pos, h⟩ := m x
  refine ⟨c, pos, _, (p x).covers, ?_, fun i hi => ⟨(p x).carrier hi, h i hi⟩⟩
  rintro _ ⟨z, _, rfl⟩
  exact ⟨C.chart x z, rfl⟩

/-- For each center use the approximating backgrounds and potentials
in a common chart. The approximate equations, weak convergence,
interior estimates, bounded extension and geometric mass facts
remain hypotheses, as does the external continuity principle. -/
theorem HasResolutionLimit.of_chart_bounds
    {P : Set (Y → ℝ)} {mass : (Y → ℝ) → Measure Y} {θ : Measure Y}
    (cont : HasPowerContinuity P mass θ) (adm : u ∈ P)
    (vol : HasHigherDensity (σ.map C.inclusion) θ)
    (mi : Measurable C.inclusion) (mu : Measurable u) (mv : Measurable v)
    {K : ℝ} (bound : ∀ y, u y - v y ≤ K) (hh : 0 < h)
    (null : ∀ᵐ y ∂mass u, y ∈ range C.inclusion)
    (volume : (mass u).restrict (range C.inclusion) =
      (τ.withDensity (fun x =>
        ENNReal.ofReal (C.spatialMatrix (u ∘ C.inclusion) x).topCoefficient)).map C.inclusion)
    (patch : ∀ x, C.IsJetPatch x V u (L x)) (margin : C.HasPatchMargins D L V)
    (mf : Measurable F) (ref : σ = τ.withDensity (fun x => ENNReal.ofReal (exp (F x))))
    (eq : ∀ x, ∃ (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (a b : ℕ → ℝ),
      Tendsto A atTop (𝓝 (C.background x)) ∧
      Tendsto a atTop (𝓝 (v (C.inclusion x))) ∧ Tendsto b atTop (𝓝 (F x)) ∧
      ∀ᶠ j in atTop, (C.jetMatrix x (V j) (A j)).PosSemidef ∧
        (C.jetMatrix x (V j) (A j)).topCoefficient =
          exp (b j + (V j (C.inclusion x) - a j) / (2 * h))) :
    mass u = exponentialStep (σ.map C.inclusion) h v u ∧
      Continuous u ∧ C.HasResolutionLimit D τ σ h (v ∘ C.inclusion) (u ∘ C.inclusion) := by
  refine HasResolutionLimit.of_bounded_extension cont adm vol mi mu mv bound hh null volume
    (fun x => (patch x).regular 0 (interior_subset (patch x).inside)) (margin.tests patch)
    mf ref ?_
  intro x
  obtain ⟨A, a, b, bg, old, density, law⟩ := eq x
  exact ⟨fun j => C.jetMatrix x (V j) (A j), a, b, (patch x).metric bg, (patch x).center,
    old, density, law⟩

end MeasureTheory.RegularMassChart
