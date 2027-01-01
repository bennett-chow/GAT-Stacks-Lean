/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Integration under real densities

Canonical withDensity formulas for nonnegative real-valued densities.
The reference measure is arbitrary; zero densities are retained in the
fractional subdensity identities.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {Λ : Measure α} {ρ η f : α → ℝ}

/-- Integrability under an actual nonnegative real density is exactly integrability of the weighted
function. -/
theorem integrable_withDensity_ofReal_iff (hρ : AEMeasurable ρ Λ)
    (hρ0 : 0 ≤ᵐ[Λ] ρ) :
    Integrable f (Λ.withDensity (fun x => ENNReal.ofReal (ρ x))) ↔
      Integrable (fun x => ρ x * f x) Λ := by
  rw [integrable_withDensity_iff_integrable_smul₀' hρ.ennreal_ofReal (by simp)]
  apply integrable_congr
  filter_upwards [hρ0] with x hx
  simp only [ENNReal.toReal_ofReal hx, smul_eq_mul]

/-- Change of measure for an actual nonnegative real density. Integrability is recorded separately
by the companion equivalence. -/
theorem integral_withDensity_ofReal (hρ : AEMeasurable ρ Λ) (hρ0 : 0 ≤ᵐ[Λ] ρ) :
    (∫ x, f x ∂Λ.withDensity (fun x => ENNReal.ofReal (ρ x))) =
      ∫ x, ρ x * f x ∂Λ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hρ.ennreal_ofReal (by simp)]
  apply integral_congr_ae
  filter_upwards [hρ0] with x hx
  simp only [ENNReal.toReal_ofReal hx, smul_eq_mul]

/-- A nonnegative density defining a finite measure is integrable at its reference measure. -/
theorem integrable_density_of_isFiniteMeasure (hρ : AEMeasurable ρ Λ)
    (hρ0 : 0 ≤ᵐ[Λ] ρ) [IsFiniteMeasure (Λ.withDensity (fun x => ENNReal.ofReal (ρ x)))] :
    Integrable ρ Λ := by
  simpa only [mul_one] using
    (integrable_withDensity_ofReal_iff hρ hρ0).1
      (integrable_const (μ := Λ.withDensity (fun x => ENNReal.ofReal (ρ x))) (1 : ℝ))

/-- A nonnegative probability density has actual reference integral one. -/
theorem integral_density_eq_one (hρ : AEMeasurable ρ Λ)
    (hρ0 : 0 ≤ᵐ[Λ] ρ) [IsProbabilityMeasure (Λ.withDensity (fun x => ENNReal.ofReal (ρ x)))] :
    (∫ x, ρ x ∂Λ) = 1 := by
  have h := integral_withDensity_ofReal (f := fun _ => (1 : ℝ)) hρ hρ0
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one] using h.symm

private theorem mul_subdensity_div {r e : ℝ} (he : 0 ≤ e) (her : e ≤ r) : r * (e / r) = e := by
  by_cases hr : r = 0
  · have he0 : e = 0 := le_antisymm (by simpa [hr] using her) he
    simp [he0]
  · field_simp

/-- A fractional subdensity weight has exactly the subdensity mass, including density zeros. -/
theorem integral_subdensity_div (hρ : AEMeasurable ρ Λ) (hρ0 : 0 ≤ᵐ[Λ] ρ)
    (hη0 : 0 ≤ᵐ[Λ] η) (hηρ : η ≤ᵐ[Λ] ρ) :
    (∫ x, η x / ρ x ∂Λ.withDensity (fun x => ENNReal.ofReal (ρ x))) = ∫ x, η x ∂Λ := by
  rw [integral_withDensity_ofReal hρ hρ0]
  apply integral_congr_ae
  filter_upwards [hη0, hηρ] with x hη0 hηρ
  exact mul_subdensity_div hη0 hηρ

/-- The fractional weighted expectation is the actual subdensity integral,
including density zeros. -/
theorem integral_mul_subdensity_div (hρ : AEMeasurable ρ Λ) (hρ0 : 0 ≤ᵐ[Λ] ρ)
    (hη0 : 0 ≤ᵐ[Λ] η) (hηρ : η ≤ᵐ[Λ] ρ) :
    (∫ x, f x * (η x / ρ x) ∂Λ.withDensity (fun x => ENNReal.ofReal (ρ x))) =
      ∫ x, η x * f x ∂Λ := by
  rw [integral_withDensity_ofReal hρ hρ0]
  apply integral_congr_ae
  filter_upwards [hη0, hηρ] with x hη0 hηρ
  calc
    ρ x * (f x * (η x / ρ x)) = (ρ x * (η x / ρ x)) * f x := by ring
    _ = η x * f x := by rw [mul_subdensity_div hη0 hηρ]

end MeasureTheory
