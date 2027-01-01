/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ShrinkMomentPatch

/-! # Smoothing and local increases from the same family of charts -/

open Filter Set
open scoped Topology

namespace Real

variable {Y I J A : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- A cover by chart patches with shifted tests and coordinate moments.
Only regular points must have a neighborhood missing the tail. -/
def HasMomentCover (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : I → LeviMean Y) (center : J → Y) (chart : J → A → Y) (U : Set Y) : Prop :=
  ∃ core K O : ℕ → Set Y, (∀ x ∈ U, ∃ i, x ∈ core i) ∧
    (∀ x ∈ U, ∃ i, ∀ᶠ z in 𝓝 x, ∀ j ≥ i, z ∉ K j) ∧
    ∀ i, HasMomentPatch E D center chart U (core i) (K i) (O i)

variable [T2Space Y] [OpensMeasurableSpace Y] {D : I → LeviMean Y}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {center : J → Y} {chart : J → A → Y} {U : Set Y} {f : Y → ℝ}

/-- The analytic local steps of Richberg replacement follow from the
chart conditions. -/
theorem HasMomentCover.richberg (h : HasMomentCover E D center chart U) :
    ∃ core K O, HasRichbergCover U (HasStrictMeans D) (SmoothInCharts center chart) core K O := by
  obtain ⟨core, K, O, cover, tail, patch⟩ := h
  exact ⟨core, K, O, .of_local_smoothing cover (fun i => (patch i).regular) tail
    (fun i => (patch i).local_smoothing)⟩

/-- A single change supported inside a prescribed open set. On its
core the change is at least the strictly positive rounding width. -/
theorem HasMomentCover.increase (h : HasMomentCover E D center chart U)
    (centers : ∀ i, Tendsto (chart i) (𝓝 0) (𝓝 (center i)))
    (cf : Continuous f) (hf : ∀ y ∈ U, HasStrictMeans D y f ∧ SmoothInCharts center chart y f)
    {x : Y} (hx : x ∈ U) {W : Set Y} (hw : IsOpen W) (xw : x ∈ W) :
    ∃ g : Y → ℝ, Continuous g ∧ f x < g x ∧ EqOn g f Wᶜ ∧
      ∀ y ∈ U, HasStrictMeans D y g ∧ SmoothInCharts center chart y g := by
  obtain ⟨core, K, O, cover, _, patch⟩ := h
  obtain ⟨i, hi⟩ := cover x hx
  have p := patch i
  obtain ⟨F, H, xf, sub, q⟩ := p.shrink (p.core_sub hi) hw xw
  have strict : ∀ y ∈ U, HasStrictMeans D y f := fun y hy => (hf y hy).1
  obtain ⟨v, δ, step⟩ := q.local_smoothing.patch
    (fun _ _ _ a b t => a.add_scaled b t) cf strict one_pos
  refine ⟨_, step.continuous cf, ?_, ?_, fun y hy =>
    ⟨step.preserves (isMaxStableGerm_strictMeans D) strict y hy,
      step.improves (isMaxStableGerm_smoothInCharts centers) y (Or.inr (hf y hy).2)⟩⟩
  · rw [← (step.on_core xf).eq_of_nhds]
    exact (lt_add_of_pos_right _ step.width).trans_le (step.above x xf)
  · intro y hy
    exact (step.outside (fun h => hy (sub h))).symm.eq_of_nhds

end Real
