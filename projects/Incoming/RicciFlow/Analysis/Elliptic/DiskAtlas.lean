/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.CoordinateCircle
import RicciFlow.Analysis.Elliptic.ShiftedMean

/-! # Translating a family of disks on an overlap

The map into the compact space only needs to be continuous on the
closed disk. Its Euclidean lift is smooth and Cauchy–Riemann near
that disk. A chart translation preserves these properties.
-/

open MeasureTheory Set Metric Complex
open scoped ContDiff

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {J : E →L[ℝ] E} {γ : ℂ → E}

/-- Translation moves the image without changing the Cauchy–Riemann equation. -/
theorem IsChartDisk.translate (h : IsChartDisk J γ) (t : E) :
    IsChartDisk J (fun w => γ w - t) := by
  refine ⟨h.1.sub contDiff_const, fun z hz => ?_⟩
  filter_upwards [h.2 z hz] with w hw
  simpa only [fderiv_sub_const] using hw

end Complex

namespace Real

variable {Y E I : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On the smaller patch all registered tests lift. Conversely the
tests include every disk in the larger chart, with the prescribed
center and boundary probability. The two corrections are treated
by the local primitive identities. -/
structure RegistersDisks (D : I → LeviMean Y) (J : E →L[ℝ] E) (z : Y → E)
    (O L : Set Y) : Prop where
  lift : ∀ i, (D i).carrier ⊆ O → (D i).HasCoordinateDisk z J
  register : ∀ (φ : ℂ → Y) (γ : ℂ → E) (ν : Measure Circle),
    IsProbabilityMeasure ν → ν.IsMulRightInvariant → IsChartDisk J γ →
    ContinuousOn φ (closedBall 0 1) → EqOn (z ∘ φ) γ (closedBall 0 1) →
    MapsTo φ (closedBall 0 1) L → ∃ j, (D j).carrier ⊆ φ '' closedBall 0 1 ∧
      (D j).center = φ 0 ∧ (D j).μ = ν.map (fun i : Circle => φ i)

variable [T2Space Y] [BorelSpace Y] {D : I → LeviMean Y} {O L : Set Y}
  {T : Y → E → Y} {z : Y → E} {J : E →L[ℝ] E}

/-- Only ordinary translations on the overlap are needed. Register
the translated disk and push the original boundary probability forward. -/
theorem RegistersDisks.translations (h : RegistersDisks D J z O L)
    (shift : ∀ t : E, ContinuousOn (fun y => T y t) {y | y ∈ O ∧ T y t ∈ L})
    (coord : ∀ y ∈ O, ∀ t, T y t ∈ L → z (T y t) = z y - t) :
    HasTranslatedTests D T z O L := by
  constructor
  intro i sub t move
  let P := fun y => T y t
  have cp : ContinuousOn P (D i).carrier :=
    (shift t).mono fun _ hy => ⟨sub hy, move hy⟩
  have mp : AEMeasurable P (D i).μ := by
    have a := cp.aemeasurable (μ := (D i).μ) (D i).compact.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem (D i).supported] at a
  have formula (y : Y) (hy : y ∈ (D i).carrier) := coord y (sub hy) t (move hy)
  refine ⟨mp, formula, ?_⟩
  obtain ⟨φ, γ, ν, hp, hi, hg, cf, eq, over, center, push⟩ := h.lift i sub
  have onto : MapsTo φ (closedBall 0 1) (D i).carrier := by
    rw [over]
    exact mapsTo_image _ _
  have same : EqOn (z ∘ (P ∘ φ)) (fun w => γ w - t) (closedBall 0 1) := by
    intro w hw
    change z (T (φ w) t) = γ w - t
    rw [formula _ (onto hw)]
    exact congrArg (fun v => v - t) (eq hw)
  obtain ⟨j, inner, at0, edge⟩ :=
    h.register _ _ ν hp hi (hg.translate t) (cp.comp cf onto) same (move.comp onto)
  refine ⟨j, ?_, ?_, ?_⟩
  · rw [over, image_image]
    exact inner
  · rw [center]
    exact at0
  · have c : Continuous (fun i : Circle => φ i) :=
      cf.comp_continuous continuous_subtype_val
        (fun i => mem_closedBall_zero_iff.mpr (Circle.norm_coe i).le)
    rw [push] at mp ⊢
    rw [AEMeasurable.map_map_of_aemeasurable mp c.measurable.aemeasurable]
    exact edge

end Real
