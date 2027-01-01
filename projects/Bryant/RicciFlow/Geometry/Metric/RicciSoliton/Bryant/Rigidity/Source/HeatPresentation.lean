/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.PointedLimits

/-! # Identifying the heat kernels of a metric flow in geometric coordinates

Slice distances alone do not specify the backward transition probabilities. A presentation
records the action of those same probabilities on smooth compactly supported test functions.
The heat evolution is the minimal nonnegative solution with the prescribed initial data.
This formulation also applies to the moving coordinates of a steady soliton.
-/

open Set Filter MeasureTheory Bamler
open scoped Topology ENNReal
noncomputable section
namespace BryantBlueprint
universe u v
variable {X : Type u} [TopologicalSpace X] {J : Set ℝ} {F : MetricFlow.{v} J}

/-- Coordinates on the actual metric-flow slices, including the transition kernels. -/
abbrev SliceCoordinates (X : Type u) [TopologicalSpace X] {J : Set ℝ} (F : MetricFlow.{v} J) :=
  (t : J) → X ≃ₜ F.Slice t

/-- The forward heat evolution acting on initial functions is dual to the pointed backward
heat flow. Its value outside the time domain serves only to make it an ordinary function. -/
def kernelEvolutionIn (e : SliceCoordinates X F) (s : J) (φ : X → ℝ) (r : ℝ) (x : X) : ℝ := by
  classical
  exact if h : r ∈ J ∧ (s : ℝ) ≤ r then
    ∫ y, φ ((e s).symm y) ∂F.kernel s ⟨r, h.1⟩ h.2 (e ⟨r, h.1⟩ x)
  else φ x

theorem kernelEvolutionIn_initial (e : SliceCoordinates X F) (s : J) (φ : X → ℝ) (x : X) :
    kernelEvolutionIn e s φ s x = φ x := by
  classical
  simp only [kernelEvolutionIn, s.property, le_refl, and_self, ↓reduceDIte]
  change ∫ y, φ ((e s).symm y) ∂F.kernel s s le_rfl (e s x) = φ x
  rw [F.kernel_refl, ProbabilityTheory.Kernel.id_apply, integral_dirac,
    (e s).symm_apply_apply]

/-- Pointwise heat equation on a closed time slab, with joint continuity up to the initial
slice and spatial smoothness at all positive elapsed times. -/
def HeatSolutionOn (smooth : (X → ℝ) → Prop) (L : ℝ → (X → ℝ) → X → ℝ)
    (a b : ℝ) (φ : X → ℝ) (w : ℝ → X → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × X => w p.1 p.2) (Icc a b ×ˢ univ) ∧ (∀ x, w a x = φ x) ∧
    ∀ t ∈ Ioc a b, smooth (w t) ∧
      ∀ x, HasDerivWithinAt (fun r => w r x) (L t (w t) x) (Icc a b) t

/-- The geometric identification of a metric flow: the slices carry the given length
distance, and their transition probabilities give the minimal positive heat evolution. -/
structure IsGeometricPresentation (e : SliceCoordinates X F) (d : J → X → X → ℝ≥0∞)
    (smooth : (X → ℝ) → Prop) (L : ℝ → (X → ℝ) → X → ℝ) : Prop where
  distance : ∀ t x y, edist (e t x) (e t y) = d t x y
  solves : ∀ (s t : J), s < t → Icc (s : ℝ) t ⊆ J → ∀ φ : X → ℝ,
    smooth φ → HasCompactSupport φ → (∀ y, 0 ≤ φ y) →
    HeatSolutionOn smooth L s t φ (kernelEvolutionIn e s φ)
  minimal : ∀ (s t : J), s < t → Icc (s : ℝ) t ⊆ J → ∀ φ : X → ℝ,
    smooth φ → HasCompactSupport φ → (∀ y, 0 ≤ φ y) → ∀ w : ℝ → X → ℝ,
    HeatSolutionOn smooth L s t φ w → (∀ r ∈ Icc (s : ℝ) t, ∀ y, 0 ≤ w r y) →
    ∀ r ∈ Icc (s : ℝ) t, ∀ y, kernelEvolutionIn e s φ r y ≤ w r y

theorem kernelEvolutionIn_nonneg (e : SliceCoordinates X F) (s : J) {φ : X → ℝ}
    (hφ : ∀ y, 0 ≤ φ y) (r : ℝ) (x : X) : 0 ≤ kernelEvolutionIn e s φ r x := by
  classical
  unfold kernelEvolutionIn
  split
  · exact integral_nonneg fun _ => hφ _
  · exact hφ x

/-- Two presentations of the same generator have the same evolution on nonnegative test
functions. No separate heat-kernel uniqueness input is needed for this identification. -/
theorem IsGeometricPresentation.evolution_eq {G : MetricFlow.{v} J}
    {e : SliceCoordinates X F} {e' : SliceCoordinates X G} {d d' : J → X → X → ℝ≥0∞}
    {smooth : (X → ℝ) → Prop} {L : ℝ → (X → ℝ) → X → ℝ}
    (he : IsGeometricPresentation e d smooth L) (he' : IsGeometricPresentation e' d' smooth L)
    (s t : J) (hst : s < t) (hJ : Icc (s : ℝ) t ⊆ J) {φ : X → ℝ}
    (hsm : smooth φ) (hsupp : HasCompactSupport φ) (hφ : ∀ y, 0 ≤ φ y)
    {r : ℝ} (hr : r ∈ Icc (s : ℝ) t) (x : X) :
    kernelEvolutionIn e s φ r x = kernelEvolutionIn e' s φ r x := by
  apply le_antisymm
  · exact he.minimal s t hst hJ φ hsm hsupp hφ _ (he'.solves s t hst hJ φ hsm hsupp hφ)
      (fun u _ y => kernelEvolutionIn_nonneg e' s hφ u y) r hr x
  · exact he'.minimal s t hst hJ φ hsm hsupp hφ _ (he.solves s t hst hJ φ hsm hsupp hφ)
      (fun u _ y => kernelEvolutionIn_nonneg e s hφ u y) r hr x

end BryantBlueprint
