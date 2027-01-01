/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscImmersion

/-! # Normalization at the center of a projection chart -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Real bilinear form pulled through a complex linear map.
The same restriction occurs in both entries. -/
def nativeDiscForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℝ] E →L[ℝ] ℝ) (K : E →L[ℂ] E) : E →L[ℝ] E →L[ℝ] ℝ :=
  A.bilinearComp (K.restrictScalars ℝ) (K.restrictScalars ℝ)

/-- Normalize one symmetric positive form. The frame is
selected pointwise, with no regular dependence on the form. -/
def nativeDiscNormalizeContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : E →L[ℝ] E →L[ℝ] ℝ),
    (∀ v w, G v w = G w v) → (∀ v, v ≠ 0 → 0 < G v v) →
    ∃ e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      Matrix.of (fun i j => G (e i) (e j)) = 1

/-- Diagonalize the actual form, then rescale by the inverse
square roots of its positive diagonal coefficients. -/
theorem native_disc_normalize : nativeDiscNormalizeContract := by
  intro E _ _ _ G hs hp
  have hsym : LinearMap.IsSymm G.toBilinForm := ⟨hs⟩
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsym
  let d := fun i => G (b i) (b i)
  have hd (i) : 0 < d i := hp _ (b.ne_zero i)
  let c := fun i => (Real.sqrt (d i))⁻¹
  have hc (i) : IsUnit (c i) :=
    isUnit_iff_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (hd i)).ne')
  refine ⟨b.isUnitSMul hc, ?_⟩
  ext i j
  rw [Matrix.of_apply, Matrix.one_apply, Module.Basis.isUnitSMul_apply,
    Module.Basis.isUnitSMul_apply, map_smul, map_smul,
    smul_apply, smul_eq_mul, smul_eq_mul]
  split_ifs with hij
  · subst j
    change (Real.sqrt (d i))⁻¹ * ((Real.sqrt (d i))⁻¹ * d i) = 1
    rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (hd i).le, inv_mul_cancel₀ (hd i).ne']
  · have h : G (b i) (b j) = 0 := hb hij
    rw [h, mul_zero, mul_zero]

end DifferentialGeometry.PDE.RicciFlow
end
