/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CentralExtensionCech
import Mathlib.Tactic.Group

/-! # Changes of local frames in continuous Čech transition functions -/

public section
noncomputable section

namespace Smoothability
variable {X ι G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (U : ι → Set X)

/-- Restrict a local frame change to a selected vertex of the actual intersection. -/
@[expose] def cechVertexValue (b : CechContinuousCochain U G 0) {n : ℕ}
    (a : Fin (n + 1) → ι) (x : cechOverlap U a) (i : Fin (n + 1)) : G :=
  b (fun _ => a i) ⟨x.1, fun _ => x.2 i⟩

/-- Changing local frames conjugates each transition by the target and source frame changes. -/
@[expose] def cechGaugeTransform (b : CechContinuousCochain U G 0)
    (g : CechContinuousCochain U G 1) : CechContinuousCochain U G 1 :=
  cechContinuousPullback U (fun _ : Fin 1 => (1 : Fin 2)) b * g *
    (cechContinuousPullback U (fun _ : Fin 1 => (0 : Fin 2)) b)⁻¹

/-- The transformed coefficient is the usual actual change-of-frame formula. -/
theorem cechGaugeTransform_apply (b : CechContinuousCochain U G 0)
    (g : CechContinuousCochain U G 1) (a : Fin 2 → ι) (x : cechOverlap U a) :
    cechGaugeTransform U b g a x = cechVertexValue U b a x 1 * g a x *
      (cechVertexValue U b a x 0)⁻¹ := rfl

/-- Restriction of a changed transition retains the corresponding original vertex values. -/
theorem cechGaugeTransform_pullback (b : CechContinuousCochain U G 0)
    (g : CechContinuousCochain U G 1) {n : ℕ} (θ : Fin 2 → Fin (n + 1))
    (a : Fin (n + 1) → ι) (x : cechOverlap U a) :
    cechContinuousPullback U θ (cechGaugeTransform U b g) a x =
      cechVertexValue U b a x (θ 1) * cechContinuousPullback U θ g a x *
        (cechVertexValue U b a x (θ 0))⁻¹ := rfl

/-- Changes of the original local frames preserve the triple-overlap cocycle equation. -/
theorem IsCechOneCocycle.gaugeTransform (b : CechContinuousCochain U G 0)
    (g : CechContinuousCochain U G 1) (hg : IsCechOneCocycle U g) :
    IsCechOneCocycle U (cechGaugeTransform U b g) := by
  intro a x
  simp only [cechGaugeTransform_pullback]
  change (cechVertexValue U b a x 2 * _ * (cechVertexValue U b a x 1)⁻¹) *
    (cechVertexValue U b a x 1 * _ * (cechVertexValue U b a x 0)⁻¹) =
      cechVertexValue U b a x 2 * _ * (cechVertexValue U b a x 0)⁻¹
  calc
    _ = cechVertexValue U b a x 2 *
      (cechContinuousPullback U (0 : Fin 3).succAbove g a x *
        cechContinuousPullback U (2 : Fin 3).succAbove g a x) *
          (cechVertexValue U b a x 0)⁻¹ := by group
    _ = _ := by rw [hg a x]

end Smoothability
