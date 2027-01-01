/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.RegularMassChart
import RicciFlow.Analysis.Elliptic.FlatContinuity

/-! # Extending and differentiating separated potentials

Continuity on the compactification and smoothness on the regular charts
play different roles. Both follow from the corresponding spatial
hypotheses when the second variable is a smooth torus potential.
-/

open Function Real AddCircle
open scoped ContDiff

namespace AddCircle

variable {p : ℝ} {b : AddCircle p × AddCircle p → ℝ}

/-- A smooth lift on the plane gives a continuous torus potential. -/
theorem continuous_of_smooth_lift (hb : ContDiff ℝ ∞ (b ∘ squareQuotient p)) :
    Continuous b :=
  (isQuotientMap_squareQuotient p).continuous_iff.mpr hb.continuous

/-- A translated torus chart is smooth for the same reason as the
original lift. Choose just one representative of the center. -/
theorem contDiff_translated_lift (hb : ContDiff ℝ ∞ (b ∘ squareQuotient p))
    (z : AddCircle p × AddCircle p) :
    ContDiff ℝ ∞ (fun t => b (z + squareQuotient p t)) := by
  obtain ⟨x, rfl⟩ := (isQuotientMap_squareQuotient p).surjective z
  have he : (fun t => b (squareQuotient p x + squareQuotient p t)) =
      (b ∘ squareQuotient p) ∘ fun t => x + t := by
    ext t
    simp [squareQuotient, Prod.mk_add_mk]
  rw [he]
  exact hb.comp (contDiff_const.add contDiff_id)

end AddCircle

namespace MeasureTheory.RegularMassChart

variable {X Y : Type*} {n : ℕ} {C : RegularMassChart X Y n}
  {p : ℝ} {b : AddCircle p × AddCircle p → ℝ} {u : X → ℝ}

/-- The separated sum extends continuously to the full product. -/
theorem extends_sum [TopologicalSpace Y] (hu : ∃ a : Y → ℝ, Continuous a ∧ u = a ∘ C.inclusion)
    (hb : ContDiff ℝ ∞ (b ∘ squareQuotient p)) :
    ∃ v : Y × AddCircle p × AddCircle p → ℝ, Continuous v ∧
      (fun x : X × AddCircle p × AddCircle p => u x.1 + b x.2) =
        v ∘ Prod.map C.inclusion id := by
  obtain ⟨a, ha, rfl⟩ := hu
  exact ⟨fun y => a y.1 + b y.2, (ha.comp continuous_fst).add
    ((continuous_of_smooth_lift hb).comp continuous_snd), rfl⟩

/-- The same sum is smooth on the regular product charts. -/
theorem smooth_sum (hu : ∀ x, ContDiffAt ℝ ∞ (u ∘ C.chart x) 0)
    (hb : ContDiff ℝ ∞ (b ∘ squareQuotient p)) (y : X × AddCircle p × AddCircle p) :
    ContDiffAt ℝ ∞ (C.productLift (fun x => u x.1 + b x.2) y) 0 := by
  have hf : ContDiffAt ℝ ∞ ((u ∘ C.chart y.1) ∘ Prod.fst) (0 : (Fin n → ℂ) × ℝ × ℝ) :=
    ContDiffAt.comp _ (show ContDiffAt ℝ ∞ (u ∘ C.chart y.1)
      ((0 : (Fin n → ℂ) × ℝ × ℝ).1) from hu y.1) contDiffAt_fst
  exact hf.add ((contDiff_translated_lift hb y.2).contDiffAt.comp _ contDiffAt_snd)

end MeasureTheory.RegularMassChart
