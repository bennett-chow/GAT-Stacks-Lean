/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the supplied and returned regular point carriers.
The first proof retains the test set in Peng Lu's move_gap from NativeDiscMarkingRowmove.
-/
import AtlasMetric

/-! # Maxima on the supplied completion

The value set before taking its supremum is preserved. The same maximizing
function composed with the inverse isometry supplies the maximum on the
other completion.
-/

noncomputable section

open UniformSpace MeasureTheory Set Manifold
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology

namespace MMPCheck

/-- Absolute differences tested by unit Lipschitz functions on the completion. -/
def completedTestValues {U : Type*} [PseudoMetricSpace U] [MeasurableSpace U]
    (μ ν : Measure U) : Set ℝ :=
  let C := Completion U
  letI : MeasurableSpace C := borel C
  let j := fun x : U => (x : C)
  {r : ℝ | ∃ f : C → ℝ, LipschitzWith 1 f ∧
    |(∫ x, f x ∂μ.map j) - ∫ x, f x ∂ν.map j| = r}

/-- Use both directions of the same completion isometry. -/
theorem completed_tests_map {U V : Type*} [PseudoMetricSpace U] [MeasurableSpace U]
    [BorelSpace U] [PseudoMetricSpace V] [MeasurableSpace V] [BorelSpace V]
    (i : U → V) (hi : Isometry i) (e : Completion U ≃ᵢ Completion V)
    (he : ∀ x : U, e x = (i x : Completion V)) (μ ν : Measure U) :
    completedTestValues (μ.map i) (ν.map i) = completedTestValues μ ν := by
  let : MeasurableSpace (Completion U) := borel _
  let : BorelSpace (Completion U) := ⟨rfl⟩
  let : MeasurableSpace (Completion V) := borel _
  let : BorelSpace (Completion V) := ⟨rfl⟩
  let a : U → Completion U := fun x => x
  let b : V → Completion V := fun x => x
  have ha : Isometry a := Completion.coe_isometry
  have hb : Isometry b := Completion.coe_isometry
  have htest (ρ : Measure U) (f : Completion V → ℝ) (hf : LipschitzWith 1 f) :
      (∫ y, f y ∂(ρ.map i).map b) = ∫ x, f (e x) ∂ρ.map a := by
    have h₁ : Continuous (fun y => f (b y)) := hf.continuous.comp hb.continuous
    have h₂ : Continuous (fun x => f (e x)) := hf.continuous.comp e.continuous
    rw [integral_map hb.continuous.measurable.aemeasurable hf.continuous.aestronglyMeasurable,
      integral_map hi.continuous.measurable.aemeasurable h₁.aestronglyMeasurable,
      integral_map ha.continuous.measurable.aemeasurable h₂.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with x
    exact congrArg f (he x).symm
  unfold completedTestValues
  ext r
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f ∘ e, by simpa using hf.comp e.isometry.lipschitzWith, ?_⟩
    rw [htest μ f hf, htest ν f hf]
    rfl
  · rintro ⟨f, hf, rfl⟩
    have hg : LipschitzWith 1 (f ∘ e.symm) := by
      simpa using hf.comp e.symm.isometry.lipschitzWith
    refine ⟨f ∘ e.symm, hg, ?_⟩
    rw [htest μ _ hg, htest ν _ hg]
    simp only [Function.comp_apply, IsometryEquiv.symm_apply_apply, a]

attribute [local instance] ComplexManifold.realIsManifold

universe u

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
local notation "II" => 𝓘(ℝ, F)

/-- Transfer both extrema through the given identification at every proper
time. Use the pushed measures on the supplied regular space. -/
theorem atlas_extrema
    [FiniteDimensional ℂ F] {V U : Type u} [TopologicalSpace V] [TopologicalSpace U]
    [ChartedSpace F V] [ChartedSpace F U]
    [IsManifold 𝓘(ℂ, F) ∞ U] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [ConnectedSpace V] [T2Space U] [ConnectedSpace U]
    (b : V ≃ₘ⟮II, II⟯ U) (g : ℝ → SmoothRiemannianMetric II U)
    {N : Type*} (T : ℝ) (D : N → N → ℝ) (G : ℝ → N → N → ℝ)
    (hsup : ∀ y z, IsLUB ((fun s => G s y z) '' Ioo 0 T) (D y z)) :
    letI : MeasurableSpace V := borel V
    letI : MeasurableSpace U := borel U
    let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional II
    let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional II
    let h := fun s => Diffeomorph.pullbackMetricCross (g s) b
    ∀ ν : ℝ → N → Measure V,
    (∀ s ∈ Ioo 0 T,
      let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
      ∀ y z, IsGreatest (completedTestValues (ν s y) (ν s z)) (G s y z)) →
    let ρ := fun s y => (ν s y).map b
    let G' := fun s y z =>
      let : PseudoMetricSpace U := (g s).toPseudoMetricSpace
      nativeDiscCompletedGap (ρ s y) (ρ s z)
    (∀ s ∈ Ioo 0 T,
      let : PseudoMetricSpace U := (g s).toPseudoMetricSpace
      ∀ y z, IsGreatest (completedTestValues (ρ s y) (ρ s z)) (G' s y z)) ∧
    ∀ y z, IsLUB ((fun s => G' s y z) '' Ioo 0 T) (D y z) := by
  let : MeasurableSpace V := borel V
  let : MeasurableSpace U := borel U
  let : BorelSpace V := ⟨rfl⟩
  let : BorelSpace U := ⟨rfl⟩
  intro _ _ h ν hmax ρ G'
  have hp (s) (hs : s ∈ Ioo 0 T) :
      let : PseudoMetricSpace U := (g s).toPseudoMetricSpace
      ∀ y z, IsGreatest (completedTestValues (ρ s y) (ρ s z)) (G s y z) := by
    let : PseudoMetricSpace V := (h s).toPseudoMetricSpace
    let : PseudoMetricSpace U := (g s).toPseudoMetricSpace
    obtain ⟨hb, ⟨e, he, _⟩, _⟩ := atlas_completion b (g s)
    intro _ y z
    rw [show completedTestValues (ρ s y) (ρ s z) =
      completedTestValues (ν s y) (ν s z) from completed_tests_map b hb e he _ _]
    exact hmax s hs y z
  have he (s) (hs : s ∈ Ioo 0 T) (y z : N) : G' s y z = G s y z :=
    (hp s hs y z).csSup_eq
  refine ⟨fun s hs y z => ?_, ?_⟩
  · rw [he s hs y z]
    exact hp s hs y z
  intro y z
  rw [Set.EqOn.image_eq (show EqOn (fun s => G' s y z) (fun s => G s y z) (Ioo 0 T)
    from fun s hs => he s hs y z)]
  exact hsup y z

end MMPCheck

end
