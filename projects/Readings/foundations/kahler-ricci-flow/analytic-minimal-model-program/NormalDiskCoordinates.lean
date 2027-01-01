/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.CoordinateLift
import RicciFlow.Analysis.Elliptic.GermDilation
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Registering a normal axis of a product

The local primitive for the old background is chosen after subtracting
the flat part. The test on a coordinate line uses normalized Haar
measure on the unit circle. A change in the speed of that line leaves
the center and the background unchanged.
-/

open Filter Set Complex MeasureTheory TopologicalSpace
open scoped Topology ContDiff

namespace Real

open MeasureTheory.RegularMassChart

variable {Y I B : Type*} [TopologicalSpace Y] [MeasurableSpace Y] {n : ℕ}
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Normal coordinates for the test family. In these coordinates 4A is
the full old primitive including f. The background primitive a omits
both f and the specified vertical quadratic. -/
def HasNormalDiskCoordinates (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (D : I → LeviMean Y) (χ : (Fin n → ℂ) → Y)
    (f : Y → ℝ) (A : (Fin n → ℂ) → ℝ) (φ : (Fin n → ℂ) → ℂ) (c : ℝ) : Prop :=
  ∃ (Z : (Fin n → ℂ) →L[ℝ] B) (J : B →L[ℝ] B) (O L : Set Y)
    (z : Y → B) (a b : Y → ℝ),
    RegistersDisks D J z O L ∧ (∀ v, Z (Complex.I • v) = J (Z v)) ∧
    ContinuousOn a L ∧ (∀ j, (D j).carrier ⊆ L → (D j).Represents a b) ∧
    ∀ᶠ v in 𝓝 0, χ v ∈ L ∧ z (χ v) = Z v ∧
      4 * A v - 2 * c * (φ v).re ^ 2 = a (χ v) + f (χ v)

variable {D : I → LeviMean Y} {χ : (Fin n → ℂ) → Y}
    {f : Y → ℝ} {A : (Fin n → ℂ) → ℝ} {φ : (Fin n → ℂ) → ℂ} {c : ℝ}

/-- Restriction to a coordinate line gives the germ required by the mean
test. The normal chart only has to be a parametrization near zero. -/
theorem HasNormalDiskCoordinates.axis (h : HasNormalDiskCoordinates B D χ f A φ c)
    (hc : Continuous χ) (k : Fin n) (r : ℝ) :
    HasRegisteredGerm B D (χ 0) f
      (adjustedAxis A (realAxis k) (imagAxis k) r c (fun z => φ ((r • z) • realAxis k))) := by
  apply HasRegisteredGerm.adjusted_dilate (φ := fun z => φ (z • realAxis k))
  obtain ⟨Z, J, O, L, z, a, b, disks, jz, ca, rep, near⟩ := h
  let line := ContinuousLinearMap.toSpanSingleton ℂ (realAxis k)
  let γ := Z.comp (line.restrictScalars ℝ)
  let K : PositiveCompacts Circle := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  have prob : IsProbabilityMeasure (Measure.haarMeasure K) :=
    ⟨Measure.haarMeasure_self (K₀ := K)⟩
  have hz : line 0 = 0 := map_zero line
  have pull : Tendsto line (𝓝 0) (𝓝 0) := hz ▸ line.continuous.tendsto 0
  refine ⟨J, O, L, z, a, b, χ ∘ line, γ, fun _ => 0, Measure.haarMeasure K, disks,
    ca, rep, hc.comp line.continuous, by rw [Function.comp_apply, hz],
    γ.contDiff, contDiff_const, prob, inferInstance, ?_⟩
  filter_upwards [pull.eventually near] with w hw
  refine ⟨hw.1, hw.2.1, ?_, ?_, ?_⟩
  · rw [γ.fderiv]
    change Z (Complex.I • realAxis k) = J (Z ((1 : ℂ) • realAxis k))
    rw [one_smul, jz]
  · simp [Complex.diskLevi]
  simp only [adjustedAxis, Complex.ofReal_one, one_mul, axisMap_eq_smul, add_zero]
  exact hw.2.2

end Real
