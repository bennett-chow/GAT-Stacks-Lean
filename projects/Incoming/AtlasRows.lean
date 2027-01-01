/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted transport of the incoming rows to the given atlas.
-/
import AtlasHeat
import AtlasTests
import PrescribedMetricHeat

/-! # Realize both heat extrema by the rows giving the terminal trace

The initial test is arbitrary. No second family of measures is chosen
after the heat trace has been obtained.
-/

noncomputable section

open Set Filter MeasureTheory Manifold UniformSpace
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BoundedContinuousFunction
open private trace_probability from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRowglue

namespace MMPCheck

universe u

attribute [local instance] ComplexManifold.realIsManifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V U : Type u} [TopologicalSpace V] [TopologicalSpace U]
    [ChartedSpace F V] [ChartedSpace F U]
    [IsManifold 𝓘(ℂ, F) ∞ V] [IsManifold 𝓘(ℂ, F) ∞ U]
    [T2Space V] [T2Space U] [SigmaCompactSpace V] [SigmaCompactSpace U]
    [ConnectedSpace V] [ConnectedSpace U]

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, F)
local notation "vol" => riemannianVolumeMeasure II V

/-- From the prescribed pullback rows and their two extremum statements
obtain probability, continuity in the labels, uniform terminal heat values,
and both extrema on the given completions. -/
theorem atlas_rows {I : RealTimeInterval} {T : ℝ} (b : V ≃ₘ⟮II, II⟯ U)
    (g : ℝ → SmoothRiemannianMetric II U)
    {N W : Type*} [TopologicalSpace N] (p : V → N) (p' : U → N)
    (hm : ∀ x, p' x = p (b.symm x)) (q : W → N) (j : W → V)
    (D : N → N → ℝ) (G : ℝ → N → N → ℝ)
    (hsup : ∀ y z, IsLUB ((fun s => G s y z) '' Ioo 0 T) (D y z)) :
    let h := fun s => Diffeomorph.pullbackMetricCross (g s) b
    let S : SolutionOn (I := II) (M := V) I := { base := { metric := h } }
    let A : SolutionOn (I := II) (M := U) I := { base := { metric := g } }
    (∃ P, nativeDiscHeatEvolution S T P) →
    ∀ k : ∀ s, N → Lp ℝ 2 (vol (h s)), ProperHeatRows S T q j p k →
    let ν := fun s y => nativeRowMeasure (vol (h s)) (k s y)
    (∀ s ∈ Ioo 0 T,
      let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional II
      let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
      ∀ y z, IsGreatest (completedTestValues (ν s y) (ν s z)) (G s y z)) →
    let ρ := fun s y => (ν s y).map b
    let gap := fun s y z =>
      let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional II
      let : PseudoMetricSpace U := (g s).toPseudoMetricSpace
      nativeDiscCompletedGap (ρ s y) (ρ s z)
    (∃ Q, nativeDiscHeatEvolution A T Q) ∧
    (∀ s ∈ Ioo 0 T, ∀ y, IsProbabilityMeasure (ρ s y)) ∧
    (∀ s ∈ Ioo 0 T, ∀ f : U →ᵇ ℝ, Continuous (fun y => ∫ x, f x ∂ρ s y)) ∧
    (∀ Q, nativeDiscHeatEvolution A T Q → ∀ s ∈ Ioo 0 T, ∀ f : U →ᵇ ℝ,
      TendstoUniformly (fun t y => Q s t f y)
        (fun y => ∫ x, f x ∂ρ s (p' y)) (𝓝[<] T)) ∧
    (∀ s ∈ Ioo 0 T,
      let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional II
      let : PseudoMetricSpace U := (g s).toPseudoMetricSpace
      ∀ y z, IsGreatest (completedTestValues (ρ s y) (ρ s z)) (gap s y z)) ∧
    ∀ y z, IsLUB ((fun s => gap s y z) '' Ioo 0 T) (D y z) := by
  intro h S A hex k hrows ν hmax ρ gap
  obtain ⟨hQ, hlim⟩ := atlas_heat b S A (fun _ _ => rfl) p ν hex
    (fun P hP s hs => (hrows.2.2 P hP s hs).1.1.2)
  obtain ⟨P, hP⟩ := hex
  have htr := fun s hs => (hrows.2.2 P hP s hs).1.1.1
  refine ⟨hQ, ?_, ?_, ?_, atlas_extrema b g T D G hsup ν hmax⟩
  · intro s hs y
    have hy := (htr s hs).1 y
    exact (Measure.isProbabilityMeasure_map_iff b.continuous.measurable.aemeasurable).mpr
      (trace_probability _ _ hy.1 hy.2)
  · intro s hs f
    let v := f.compContinuous (⟨b, b.continuous⟩ : C(V, U))
    have he (y : N) : (∫ x, f x ∂ρ s y) = ∫ x, v x ∂ν s y :=
      integral_map b.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable
    simp only [he]
    exact ((htr s hs).2 v).1
  · intro Q hE s hs f
    simp only [hm]
    exact hlim Q hE s hs f

end MMPCheck

end
