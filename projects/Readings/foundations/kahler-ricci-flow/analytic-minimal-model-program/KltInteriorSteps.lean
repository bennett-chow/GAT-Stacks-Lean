/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.RegularTrajectory
import RicciFlow.Analysis.Elliptic.KltApproximation

/-! # Spatial equations on the affine path -/

open Real Set
open scoped ContDiff

namespace MeasureTheory.RegularMassChart

variable {X Y I E : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] {n : ℕ} {C : RegularMassChart X Y n}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : X → Matrix (Fin n) (Fin n) ℂ} {A : ℝ → I → LeviMean Y}
  {P : ℝ → Set (X → ℝ)} {m : ℝ → (X → ℝ) → Measure X} {τ μ : Measure X}
  {R : X → ℝ} {b : ℝ} {θ : Measure Y}

/-- The volume calculation is shared by all pairs of times. The
smoothing estimates can depend on the pair and the strict input. -/
theorem HasInteriorSteps.of_klt_estimates (volume : HasKltVolume C.inclusion μ θ)
    (model : ∀ t ∈ Ioo 0 b, (C.atTime B t).HasStokesModel E (A t) τ (P t) (m t))
    (frame : ∀ t ∈ Ioo 0 b, (C.atTime B t).HasVolumeFrame τ μ R)
    (data : ∀ r t : ℝ, 0 < r → r < t → t < b → ∀ f : Y → ℝ, Continuous f →
      (∀ y ∈ range C.inclusion, HasStrictMeans (A r) y f) →
      (∀ x, ContDiffAt ℝ ∞ ((f ∘ C.inclusion) ∘ C.chart x) 0) →
      (C.atTime B t).HasSpatialData (A t) τ μ θ (t - r) f) :
    C.HasInteriorSteps B b E A τ μ R P m := by
  refine ⟨model, frame, ?_⟩
  intro r t hr rt ht f cf strict smooth
  exact (data r t hr rt ht f cf strict smooth).approximation volume (sub_pos.mpr rt)

end MeasureTheory.RegularMassChart
