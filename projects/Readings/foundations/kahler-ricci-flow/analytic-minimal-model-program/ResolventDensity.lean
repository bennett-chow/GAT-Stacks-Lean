/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.LogVolumePower
import RicciFlow.Analysis.Elliptic.ExceptionalNull
import RicciFlow.Analysis.Elliptic.MeanClosure

/-! # The log density of the actual implicit solution

Admissibility supplies a continuous extension of the output. The
equation then identifies the pushed measure, even when the increment
depends on the spatial and flat variables jointly.
-/

namespace MeasureTheory

variable {X Y I : Type*} [MeasurableSpace X] [TopologicalSpace Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y] [CompactSpace Y]
  {D : I → Real.LeviMean Y} {ι : X → Y} {P : Set (X → ℝ)}
  {m : (X → ℝ) → Measure X} {σ : Measure X} {θ : Measure Y} [IsFiniteMeasure θ]
  {v F : Y → ℝ} {u : X → ℝ} {p h : ℝ}

/-- The same p works after the exponential change of density. The
logarithm changes by the increment divided by twice the step. -/
theorem SolvesExponentialStep.log_volume (sol : SolvesExponentialStep P m σ h (v ∘ ι) u)
    (admissible : Real.IsMeanClass D ι P) (mi : Measurable ι) (cv : Continuous v)
    (vol : HasLogVolumePower (σ.map ι) θ F p) :
    ∃ U : Y → ℝ, Continuous U ∧ u = U ∘ ι ∧
      HasLogVolumePower ((m u).map ι) θ (fun y => F y + (U y - v y) / (2 * h)) p := by
  obtain ⟨U, cu, ext, _⟩ := (admissible u).mp sol.1
  refine ⟨U, cu, ext, ?_⟩
  rw [sol.2, ext, exponentialStep_map mi cv.measurable cu.measurable]
  exact vol.add_continuous ((cu.sub cv).div_const _)

end MeasureTheory
