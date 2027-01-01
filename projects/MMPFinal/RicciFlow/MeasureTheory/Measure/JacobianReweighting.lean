/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.WeightedPushforward

/-!
# Jacobians after changing reference densities

A proved Jacobian identity is transported to new positive finite source
densities. The returned Jacobian is the explicit quotient of densities.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory
/-- Reweight both reference measures in a genuine change-of-variables identity.
The source density is nonzero and finite almost everywhere, so cancellation
cannot be hidden by extended-real division. -/
theorem map_withDensity_reweighted_jacobian
    {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    {μ : Measure A} {ν : Measure Z} {φ : A → Z}
    {j b : A → ℝ≥0∞} {c : Z → ℝ≥0∞}
    (hφ : Measurable φ) (hj : Measurable j)
    (hb : Measurable b) (hc : Measurable c)
    (hb0 : ∀ᵐ a ∂μ, b a ≠ 0) (hbtop : ∀ᵐ a ∂μ, b a ≠ ∞)
    (hJac : Measure.map φ (μ.withDensity j) = ν) :
    Measure.map φ ((μ.withDensity b).withDensity
      (fun a => j a * c (φ a) / b a)) = ν.withDensity c := by
  have hweight : Measurable (fun a => j a * c (φ a) / b a) :=
    (hj.mul (hc.comp hφ)).div hb
  have he : (μ.withDensity b).withDensity (fun a => j a * c (φ a) / b a) =
      μ.withDensity (j * (c ∘ φ)) := by
    rw [← withDensity_mul μ hb hweight]
    apply withDensity_congr_ae
    filter_upwards [hb0, hbtop] with a h0 htop
    change b a * (j a * c (φ a) / b a) = j a * c (φ a)
    rw [div_eq_mul_inv, mul_left_comm, ENNReal.mul_inv_cancel h0 htop, mul_one]
  rw [he, withDensity_mul μ hj (hc.comp hφ), map_withDensity_comp_eq hφ hc, hJac]
end MeasureTheory

