/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integral bounds from local oscillation

A one-sided oscillation bound on a set of positive finite volume controls a
value by the average on that set. For a nonnegative integrable function, a
bound on its total mass and a lower bound for the set's volume give a
pointwise bound and an integral bound against any probability measure.

The two measures in the last theorem are intentionally distinct. In the
near-ball step of Bamler's Theorem 7.1, `μ` is Riemannian slice volume and `ν`
is the actual conjugate heat-kernel probability. The geometric oscillation,
mass, and volume estimates are separate inputs to this general averaging
step; this module does not assert the heat-kernel estimate itself.
-/

set_option autoImplicit false

open Set
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
  {A : Set X} {f : X → ℝ} {c D M V : ℝ}

/-- Integrating a one-sided oscillation bound controls a value by the local
average. Positivity of `μ.real A` also excludes infinite measure for `A`. -/
theorem le_setIntegral_div_add_of_le_add
    (hA : MeasurableSet A) (hvol : 0 < μ.real A)
    (hf : IntegrableOn f A μ) (h : ∀ q ∈ A, c ≤ f q + D) :
    c ≤ (∫ q in A, f q ∂μ) / μ.real A + D := by
  have hfinite : μ A ≠ ∞ := by
    intro htop
    simp [Measure.real, htop] at hvol
  have havg := setIntegral_ge_of_const_le_real hA hfinite
    (fun q hq => sub_le_iff_le_add.mpr (h q hq)) hf
  exact sub_le_iff_le_add.mp ((le_div_iff₀ hvol).mpr havg)

/-- A total mass bound and a positive volume lower bound turn a one-sided
local oscillation estimate into a pointwise estimate. -/
theorem le_div_add_of_integral_le_of_le_add
    (hA : MeasurableSet A) (hf : Integrable f μ)
    (hn : 0 ≤ᵐ[μ] f) (hM : (∫ q, f q ∂μ) ≤ M)
    (hV : 0 < V) (hvol : V ≤ μ.real A)
    (h : ∀ q ∈ A, c ≤ f q + D) :
    c ≤ M / V + D := by
  have hpos : 0 < μ.real A := hV.trans_le hvol
  have hMnonneg : 0 ≤ M := (integral_nonneg_of_ae hn).trans hM
  have hmass : (∫ q in A, f q ∂μ) ≤ M :=
    (setIntegral_le_integral hf hn).trans hM
  calc
    c ≤ (∫ q in A, f q ∂μ) / μ.real A + D :=
      le_setIntegral_div_add_of_le_add hA hpos hf.integrableOn h
    _ ≤ M / μ.real A + D :=
      add_le_add (div_le_div_of_nonneg_right hmass hpos.le) le_rfl
    _ ≤ M / V + D :=
      add_le_add (div_le_div_of_nonneg_left hMnonneg hV hvol) le_rfl

/-- A local oscillation bound, a mass bound for `μ`, and a positive
`μ`-volume lower bound control the integral over the same set against a
probability measure `ν`. The pairwise oscillation assumption forces `D ≥ 0`. -/
theorem setIntegral_le_div_add_of_oscillation [IsProbabilityMeasure ν]
    (hA : MeasurableSet A) (hf : Integrable f μ)
    (hn : 0 ≤ᵐ[μ] f) (hM : (∫ q, f q ∂μ) ≤ M)
    (hV : 0 < V) (hvol : V ≤ μ.real A)
    (hfν : IntegrableOn f A ν)
    (h : ∀ p ∈ A, ∀ q ∈ A, f p ≤ f q + D) :
    (∫ p in A, f p ∂ν) ≤ M / V + D := by
  have hpos : 0 < μ.real A := hV.trans_le hvol
  obtain ⟨p, hp⟩ := nonempty_of_measureReal_ne_zero hpos.ne'
  have hD : 0 ≤ D := by
    simpa only [le_add_iff_nonneg_right] using h p hp p hp
  have hMnonneg : 0 ≤ M := (integral_nonneg_of_ae hn).trans hM
  have hbound : 0 ≤ M / V + D := add_nonneg (div_nonneg hMnonneg hV.le) hD
  calc
    (∫ p in A, f p ∂ν) ≤ ∫ _ in A, M / V + D ∂ν :=
      setIntegral_mono_on hfν (integrable_const _).integrableOn hA
        (fun q hq => le_div_add_of_integral_le_of_le_add hA hf hn hM hV hvol (h q hq))
    _ = ν.real A * (M / V + D) := by
      simp only [setIntegral_const, smul_eq_mul]
    _ ≤ M / V + D := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (measureReal_le_one (μ := ν) (s := A)) hbound

end MeasureTheory
