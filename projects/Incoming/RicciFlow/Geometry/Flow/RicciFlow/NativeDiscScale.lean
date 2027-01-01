/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSpectrum

/-! # Complex scaling of the real Levi form -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Complex homogeneity with the full real normalization. -/
def nativeDiscScaleContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → ℝ) (x v : E) (z : ℂ),
    nativeDiscLevi f x (z • v) = ‖z‖ ^ 2 * nativeDiscLevi f x v

/-- Expand both slots before adding the rotated direction.
The mixed real terms cancel without a choice of complex basis. -/
theorem native_disc_scale : nativeDiscScaleContract := by
  intro E _ _ f x v z
  have hv : z • v = z.re • v + z.im • (Complex.I • v) := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have hi : Complex.I • (z • v) = z.re • (Complex.I • v) - z.im • v := by
    rw [hv, smul_add, smul_comm Complex.I z.re, smul_comm Complex.I z.im,
      ← mul_smul, Complex.I_mul_I, neg_one_smul, smul_neg, sub_eq_add_neg]
  unfold nativeDiscLevi
  rw [hi, hv, Complex.sq_norm, Complex.normSq_apply]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul]
  ring

end DifferentialGeometry.PDE.RicciFlow
end
