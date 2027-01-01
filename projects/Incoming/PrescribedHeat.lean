/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the incoming heat rows on the prescribed atlas.
-/
import ChosenMetric
import AtlasRows

/-! # The two extrema, heat evolution and marked bounds on the supplied metric

A pushforward of a probability measure alone does not specify a heat
row. For every bounded continuous initial datum use the uniform
terminal trace for every heat evolution in the given atlas.
-/

noncomputable section

open Metric GromovHausdorff
open Set Filter MeasureTheory Manifold Bundle ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology BoundedContinuousFunction

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V Z : Type} [TopologicalSpace V] [TopologicalSpace Z]
    [ChartedSpace F V] [ChartedSpace F Z]
    [IsManifold 𝓘(ℂ, F) ∞ V] [IsManifold 𝓘(ℂ, F) ∞ Z]
    [T2Space V] [T2Space Z] [SigmaCompactSpace V] [SigmaCompactSpace Z]
    [ConnectedSpace V] [ConnectedSpace Z]

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace Z := borel Z
private local instance : BorelSpace Z := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, F)

variable {Y N W : Type} [TopologicalSpace Y] [TopologicalSpace N]

/-- Heat rows on the prescribed manifold with the given time-dependent
metric. One target identification serves for the heat distance, the
marked convergence, the sharp GH bound and whole fibers. -/
def PrescribedHeat {T τ : ℝ} (hτ : τ ∈ Ioo 0 T) (g : ℝ → SmoothRiemannianMetric II Z)
    (p : Z → Y) (πC : Y → N) {S X : Type} [MetricSpace X]
    (i : S → X) (l : S → N) : Prop :=
  let I := RealTimeInterval.openInterval 0 T τ hτ
  let A : SolutionOn (I := II) (M := Z) I := { base := { metric := g } }
  ∃ _ : CompactSpace X, ∃ _ : Nonempty X, ∃ e : X ≃ₜ N, (∀ x, e (i x) = l x) ∧
  (∀ u : X → N, Continuous u → (∀ x, u (i x) = l x) → u = e) ∧
  (∃ Q, nativeDiscHeatEvolution A T Q) ∧
  ∃ ρ : ℝ → N → Measure Z,
    (∀ s ∈ Ioo 0 T, ∀ y, IsProbabilityMeasure (ρ s y)) ∧
    (∀ s ∈ Ioo 0 T, ∀ f : Z →ᵇ ℝ, Continuous (fun y => ∫ x, f x ∂ρ s y)) ∧
    (∀ Q, nativeDiscHeatEvolution A T Q → ∀ s ∈ Ioo 0 T, ∀ f : Z →ᵇ ℝ,
      TendstoUniformly (fun t y => Q s t f y)
        (fun y => ∫ x, f x ∂ρ s (πC (p y))) (𝓝[<] T)) ∧
    let G := fun s y z =>
      let : LocallyCompactSpace Z := Manifold.locallyCompact_of_finiteDimensional II
      let : PseudoMetricSpace Z := (g s).toPseudoMetricSpace
      nativeDiscCompletedGap (ρ s y) (ρ s z)
    let D := fun y z => dist (e.symm y) (e.symm z)
    (∀ s ∈ Ioo 0 T,
      let : LocallyCompactSpace Z := Manifold.locallyCompact_of_finiteDimensional II
      let : PseudoMetricSpace Z := (g s).toPseudoMetricSpace
      ∀ y z, IsGreatest (completedTestValues (ρ s y) (ρ s z)) (G s y z)) ∧
    (∀ y z, IsLUB ((fun s => G s y z) '' Ioo 0 T) (D y z)) ∧
    TendstoUniformly (fun s (w : N × N) => G s w.1 w.2)
      (fun w => D w.1 w.2) (𝓝[<] T) ∧
    (∀ y z, D y z = limUnder (𝓝[<] T) (fun s => G s y z)) ∧
    ∃ L : ℝ → Slice.{0} X, (∀ t ∈ Ioo (-T) 0, Represents (g (T + t)) p πC e (L t)) ∧
      let mark := fun t => (L t).map
      let E := graphError mark
      let H₀ := fun t => ghDist (L t).space X
      let R₀ := fun t => ⨆ y, diam ((mark t) ⁻¹' {y})
      markedAt mark (𝓝[<] 0) ∧ (∀ t, H₀ t ≤ E t / 2 ∧ R₀ t ≤ E t) ∧
        Tendsto E (𝓝[<] 0) (𝓝 0) ∧ Tendsto H₀ (𝓝[<] 0) (𝓝 0) ∧
        Tendsto R₀ (𝓝[<] 0) (𝓝 0)

/-- Apply the heat comparison to the very rows appearing in the marked
limit. The slices, including their maps, do not change. -/
theorem prescribed_atlas_heat {T τ : ℝ} {hτ : τ ∈ Ioo 0 T}
    (b : V ≃ₘ⟮II, II⟯ Z) (a : Z ≃ₜ V) (ha : ∀ x, b.symm x = a x)
    (g : ℝ → SmoothRiemannianMetric II Z) {p : V → Y} {πC : Y → N} {q : W → N} {j : W → V}
    {S X : Type} [MetricSpace X] {i : S → X} {l : S → N}
    (h : ChosenHeat hτ (fun s => Diffeomorph.pullbackMetricCross (g s) b) p πC q j i l) :
    PrescribedHeat hτ g (p ∘ a) πC i l := by
  let I := RealTimeInterval.openInterval 0 T τ hτ
  let H := fun s => Diffeomorph.pullbackMetricCross (g s) b
  obtain ⟨cx, nx, e, he, hu, _, _, hQ, r, hr, _, _, hl⟩ := h
  let G := fun s => properRowGap (H s) (r s)
  let D := fun y z => dist (e.symm y) (e.symm z)
  obtain ⟨hmark, _, hlim, _, _, hsup, hmax, L, hL, hm⟩ := hl
  obtain ⟨hex, hp, hc, ht, hmx, hsu⟩ := atlas_rows (I := I) (T := T) b g
    (πC ∘ p) (πC ∘ p ∘ a) (fun x => congrArg (πC ∘ p) (ha x).symm)
    q j D G hsup hQ r hr hmax
  let ρ := fun s y => (nativeRowMeasure (riemannianVolumeMeasure II V (H s)) (r s y)).map b
  obtain ⟨e', he', _, huni, _⟩ := hmark
  have heq : e' = e := Homeomorph.ext (congrFun (hu e' e'.continuous he'))
  subst e'
  refine ⟨cx, nx, e, he, hu, hex, ρ, hp, hc, ht, hmx, hsu, ?_, ?_, L, ?_, hm⟩
  · have hgap : (fun s (w : N × N) => G s w.1 w.2) =
        (fun s (w : N × N) =>
          let : LocallyCompactSpace Z := Manifold.locallyCompact_of_finiteDimensional II
          let : PseudoMetricSpace Z := (g s).toPseudoMetricSpace
          nativeDiscCompletedGap (ρ s w.1) (ρ s w.2)) := by
      funext s w
      exact ((atlas_completion b (g s)).2.2 _ _).symm
    rw [← hgap]
    exact huni
  · intro y z
    refine (hlim y z).trans (congrArg (limUnder (𝓝[<] T)) (funext fun s => ?_))
    exact ((atlas_completion b (g s)).2.2 _ _).symm
  intro t ht'
  have hw := atlas_represents b (g (T + t)) (hL t ht')
  rw [show p ∘ b.symm = p ∘ a from funext fun x => congrArg p (ha x)] at hw
  exact hw

end MMPCheck
end
