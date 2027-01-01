/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.Energy.DirichletQuotient

/-! # Dirichlet quotients with the genuine moving-metric energy error -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace RicciFlow.Analysis.Parabolic

/-- A Dirichlet-energy error bounded by a multiple of that energy only adds
the same multiple to the frequency growth coefficient. -/
theorem quotient_bound_add_dirichlet_error {e d ep dp r K L B : ℝ}
    (he : 0 < e) (hr : r ≤ L * d)
    (hb : (dp * e - d * ep) / e ^ 2 ≤ K * (d / e) + B) :
    ((dp + r) * e - d * ep) / e ^ 2 ≤ (K + L) * (d / e) + B := by
  have herr : r / e ≤ L * (d / e) := by
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hr he.le
  calc
    _ = (dp * e - d * ep) / e ^ 2 + r / e := by field_simp; ring
    _ ≤ (K * (d / e) + B) + L * (d / e) := add_le_add hb herr
    _ = _ := by ring

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The actual two differential inequalities used in signed backward
uniqueness, retaining a controlled error in the Dirichlet derivative. -/
theorem integral_frequency_bounds_with_dirichlet_error
    (u z V R : C(X, ℝ)) {energy dirichlet : ℝ → ℝ} {t A K L r : ℝ}
    (henergy : energy t = ∫ x, (u x) ^ 2 ∂μ) (hpositive : 0 < energy t)
    (hdirichlet : dirichlet t = ∫ x, z x * u x ∂μ) (hDnonneg : 0 ≤ dirichlet t)
    (hE : HasDerivAt energy (-2 * dirichlet t + ∫ x, (2 * V x - R x) * (u x) ^ 2 ∂μ) t)
    (hD : HasDerivAt dirichlet (-2 * (∫ x, (z x) ^ 2 ∂μ) +
      2 * (∫ x, z x * (V x * u x) ∂μ) + r) t)
    (hA : 0 ≤ A) (hV : ∀ x, |V x| ≤ A) (hR : ∀ x, R x ≤ K)
    (hr : r ≤ L * dirichlet t) :
    (deriv dirichlet t * energy t - dirichlet t * deriv energy t) / (energy t) ^ 2 ≤
      (K + L) * (dirichlet t / energy t) + A ^ 2 / 2 ∧
    -(2 * (dirichlet t / energy t) + (2 * A + K)) * energy t ≤ deriv energy t := by
  let D₀ := fun s => dirichlet s - r * (s - t)
  have hD₀ : HasDerivAt D₀ (-2 * (∫ x, (z x) ^ 2 ∂μ) +
      2 * (∫ x, z x * (V x * u x) ∂μ)) t := by
    have hh := hD.sub (((hasDerivAt_id t).sub_const t).const_mul r)
    convert hh using 1 <;> first | rfl | simp
  have hval : D₀ t = dirichlet t := by simp [D₀]
  have he₀ : HasDerivAt energy (-2 * D₀ t + ∫ x, (2 * V x - R x) * (u x) ^ 2 ∂μ) t :=
    hval.symm ▸ hE
  obtain ⟨hb, he⟩ := DifferentialGeometry.Analysis.integral_frequency_differential_bounds μ
    u z V R henergy hpositive (hval.trans hdirichlet) (hval.symm ▸ hDnonneg)
    he₀ hD₀ hA hV hR
  rw [hval] at hb he
  refine ⟨?_, he⟩
  rw [hD.deriv]
  apply quotient_bound_add_dirichlet_error hpositive hr
  simpa only [hD₀.deriv] using hb

end RicciFlow.Analysis.Parabolic
