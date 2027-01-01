/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Matrix.Determinant
import RicciFlow.Geometry.Flow.RicciFlow.NativeMatrixStep

/-! # Change of frame for the Poisson derivative -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open FCapacityCanonicalApproximation

/-- Identify the real trace by differentiating the quotient of
Gram determinants at zero in either basis. -/
def nativeGramFrameContract : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
    (b c : Module.Basis (Fin m) ℝ V) (A B : V [⋀^Fin 2]→L[ℝ] ℝ) (J : V →L[ℝ] V),
    0 < (gram b A J).det → 0 < (gram c A J).det →
      ((gram b A J)⁻¹ * gram b B J).trace = ((gram c A J)⁻¹ * gram c B J).trace

private theorem det_ratio_deriv {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (ha : 0 < A.det) :
    HasDerivAt (fun t : ℝ => (A + t • B).det / A.det) (A⁻¹ * B).trace 0 := by
  have hl : HasDerivAt (fun t : ℝ => A + t • B) B 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const B).const_add A).congr_deriv (one_smul ℝ B)
  have hd := DifferentialGeometry.Integral.Measure.hasDerivAt_det_eq_det_mul_trace_inv_mul
    (fun t : ℝ => A + t • B) B 0
    (fun i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp hl i) j)
    (by simpa using isUnit_iff_ne_zero.mpr ha.ne')
  refine (hd.div_const A.det).congr_deriv ?_
  simp only [zero_smul, add_zero]
  exact mul_div_cancel_left₀ _ ha.ne'

private theorem gram_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
    (b : Module.Basis (Fin m) ℝ V) (A B : V [⋀^Fin 2]→L[ℝ] ℝ) (J : V →L[ℝ] V) (s : ℝ) :
    gram b (A + s • B) J = gram b A J + s • gram b B J := by
  ext i j
  rw [gram_apply, Matrix.add_apply, Matrix.smul_apply, gram_apply, gram_apply]
  rfl

/-- The same normalized derivative is computed in either frame. -/
theorem native_gram_frame : nativeGramFrameContract := by
  intro V _ _ m b c A B J hb hc
  have hd := det_ratio_deriv _ (gram b B J) hb
  have he := det_ratio_deriv _ (gram c B J) hc
  apply hd.unique
  refine he.congr_of_eventuallyEq (Eventually.of_forall ?_)
  intro s
  dsimp only
  rw [← gram_line, ← gram_line, gram_det_ratio_basis b c]

end DifferentialGeometry.PDE.RicciFlow
end
