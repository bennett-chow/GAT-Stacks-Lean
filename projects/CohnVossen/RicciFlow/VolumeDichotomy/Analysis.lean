/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic

/-! # Analytic contracts for the volume dichotomy

This is conditional infrastructure, not a proof of the manuscript's geometric inputs.
Source: `VolumeDichotomy02.tex`, equations `partition`, `scalar-base`, `signed-band`.
The Gaussian transpose below is the expression obtained *after* using the normalized
four-dimensional soliton identities. Its identification with the distributional
pairing of Q is an OPEN integration-by-parts obligation.
-/

noncomputable section
open MeasureTheory Set
namespace RicciFlow.VolumeDichotomy

variable {X : Type*} [MeasurableSpace X]

/-- The manuscript's Gaussian weight, with the same parameter T. -/
def gaussianWeight (f : X → ℝ) (T : ℝ) (x : X) : ℝ := Real.exp (-f x / T)

/-- The explicit formal transpose of Q on the Gaussian, after using
Δf = 2-S and |∇f|² = f-S. No distributional identification is claimed here. -/
def gaussianTranspose (f S : X → ℝ) (T : ℝ) (x : X) : ℝ :=
  ((1 - S x) - (1 - T⁻¹) *
    (2 - T⁻¹ * f x - (1 - T⁻¹) * S x)) * gaussianWeight f T x

def transposePairing (μ : Measure X) (f S F : X → ℝ) (T : ℝ) : ℝ :=
  ∫ x, F x * gaussianTranspose f S T x ∂μ

def partitionFunction (μ : Measure X) (f F : X → ℝ) (T : ℝ) : ℝ :=
  ∫ x, F x * gaussianWeight f T x ∂μ

/-- Nontrivial analytic leaves needed for the signed/tail cancellation.
B is the scalar-band density; its geometric construction remains open. -/
structure WeightedStages (μ : Measure X) (f S W V : X → ℝ)
    (B : ℝ → X → ℝ) (ρ T₀ C η : ℝ) where
  rho_pos : 0 < ρ
  rho_lt_half : ρ < 1 / 2
  threshold : 4 ≤ T₀
  constant_pos : 0 < C
  eta_pos : 0 < η
  eta_lt_one : η < 1
  weight_integrable : ∀ T, T₀ ≤ T →
    Integrable (fun x => W x * gaussianTranspose f S T x) μ
  correction_integrable : ∀ T, T₀ ≤ T →
    Integrable (fun x => V x * gaussianTranspose f S T x) μ
  band_integrable : ∀ T, T₀ ≤ T →
    Integrable (fun x => B T x * gaussianWeight f T x) (μ.restrict {x | S x ≤ 4})
  tail_error : ℝ → ℝ
  signed_error : ℝ → ℝ
  tail : ∀ T, T₀ ≤ T → transposePairing μ f S W T ≤
    (∫ x in {x | S x ≤ 4}, B T x * gaussianWeight f T x ∂μ) + tail_error T
  signed : ∀ T, T₀ ≤ T → transposePairing μ f S V T +
    (1 - ρ) * (∫ x in {x | S x ≤ 4}, B T x * gaussianWeight f T x ∂μ)
      ≤ signed_error T
  error_bound : ∀ T, T₀ ≤ T →
    (1 - ρ) * tail_error T + signed_error T ≤ C * T ^ (1 - η)

/-- Signed cancellation really removes the unknown scalar-band integral.
The error envelope is an explicit input, not an asserted analytic estimate. -/
theorem assemble_weighted_stages (μ : Measure X) (f S W V : X → ℝ)
    (B : ℝ → X → ℝ) (ρ T₀ C η : ℝ)
    (h : WeightedStages μ f S W V B ρ T₀ C η) {T : ℝ} (hT : T₀ ≤ T) :
    transposePairing μ f S (fun x => (1 - ρ) * W x + V x) T ≤ C * T ^ (1 - η) := by
  have hlin : transposePairing μ f S (fun x => (1 - ρ) * W x + V x) T =
      (1 - ρ) * transposePairing μ f S W T + transposePairing μ f S V T := by
    simp only [transposePairing]
    simp_rw [add_mul, mul_assoc]
    rw [integral_add ((h.weight_integrable T hT).const_mul (1 - ρ))
      (h.correction_integrable T hT), integral_const_mul]
  rw [hlin]
  have htail := mul_le_mul_of_nonneg_left (h.tail T hT)
    (show (0 : ℝ) ≤ 1 - ρ by linarith [h.rho_lt_half])
  have hsigned := h.signed T hT
  have herr := h.error_bound T hT
  nlinarith

/-- The pointwise part of `maincal`, kept separate from the unresolved regularity
and distributional assertions. The lower bound rules out a zero-weight shortcut. -/
structure WeightBounds (S F : X → ℝ) (p c C : ℝ) : Prop where
  p_pos : 0 < p
  p_lt_one : p < 1
  c_pos : 0 < c
  C_pos : 0 < C
  lower : ∀ x, c ≤ F x
  upper : ∀ x, F x ≤ C * (1 + S x ^ (1 - p))

/-- The three-dimensional algebra behind D = 2|Ric|²-S².
The identification of these numbers with curvature eigenvalues is geometric debt. -/
theorem curvature_defect_identity (u z w : ℝ) :
    2 * ((u + z)^2 + (u + w)^2 + (z + w)^2) -
      (2 * (u + z + w))^2 = -4 * (u*z + u*w + z*w) := by ring

theorem curvature_defect_nonpos {u z w : ℝ}
    (hu : 0 ≤ u) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    2 * ((u + z)^2 + (u + w)^2 + (z + w)^2) -
      (2 * (u + z + w))^2 ≤ 0 := by
  rw [curvature_defect_identity]
  have := mul_nonneg hu hz
  have := mul_nonneg hu hw
  have := mul_nonneg hz hw
  nlinarith

/-- Exact first-order partition identity required before the ODE step.
Differentiation under the integral and the identity are open producer obligations. -/
structure PartitionStage (μ : Measure X) (f S F : X → ℝ) (T₀ : ℝ) where
  derivative : ℝ → ℝ
  hasDeriv : ∀ T, T₀ ≤ T → HasDerivAt (partitionFunction μ f F) (derivative T) T
  identity : ∀ T, T₀ ≤ T →
    (1 - T⁻¹) * (T * derivative T - partitionFunction μ f F T) =
      transposePairing μ f S F T +
      ∫ x, (((2 * S x - 1) * T⁻¹ - T⁻¹^2 * S x) * F x) *
        gaussianWeight f T x ∂μ

end RicciFlow.VolumeDichotomy
