/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Matrix.Determinant
import RicciFlow.Geometry.Flow.RicciFlow.NativeKahlerConnection

/-! # Hessian of the log volume at an identity Gram matrix -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Twice the Hessian of log √det in a constant frame.
The matrix is the identity at the chosen point alone. -/
def nativeLogHessianContract : Prop :=
  ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (A : E → Matrix (Fin m) (Fin m) ℝ) (z : E),
    ContDiffAt ℝ ∞ A z → A z = 1 → ∀ v w : E,
    2 * fderiv ℝ (fderiv ℝ (fun p => Real.log (Real.sqrt (A p).det))) z v w =
      (∑ i, fderiv ℝ (fderiv ℝ (fun p => A p i i)) z v w) -
        ∑ i, ∑ j, fderiv ℝ (fun p => A p i j) z v * fderiv ℝ (fun p => A p j i) z w

section Calculation

variable {m : ℕ}
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

private def logVol (X : Mat) : ℝ := Real.log (Real.sqrt X.det)

private theorem logVol_regular (X : Mat) (hx : 0 < X.det) : ContDiffAt ℝ ∞ logVol X :=
  (Real.contDiffAt_log.mpr (Real.sqrt_pos.mpr hx).ne').comp X
    (Matrix.contDiff_det.contDiffAt.sqrt hx.ne')

private theorem logVol_derivative (X Y : Mat) (hx : 0 < X.det) :
    fderiv ℝ logVol X Y = (X⁻¹ * Y).trace / 2 := by
  have hd : DifferentiableAt ℝ (fun A : Mat => Real.sqrt A.det) X :=
    ((Matrix.contDiff_det (𝕜 := ℝ) (n := 1)).contDiffAt.sqrt hx.ne').differentiableAt_one
  have hn := (Real.sqrt_pos.mpr hx).ne'
  unfold logVol
  erw [(hd.hasFDerivAt.log hn).fderiv]
  change (Real.sqrt X.det)⁻¹ *
    fderiv ℝ (fun A : Mat => Real.sqrt A.det) X Y = _
  rw [Matrix.fderiv_sqrt_det_apply X Y hx]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem eval_two {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (z : E) (h : ContDiffAt ℝ ∞ f z) (v w : E) :
    fderiv ℝ (fun p => fderiv ℝ f p w) z v = fderiv ℝ (fderiv ℝ f) z v w := by
  have hd := (h.fderiv_right (m := 1) (by simp)).differentiableAt_one
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

private theorem twice_logVol (A : E → Mat) (z : E) (h : ContDiffAt ℝ ∞ A z)
    (hz : A z = 1) (v w : E) :
    2 * fderiv ℝ (fderiv ℝ (logVol ∘ A)) z v w =
      (fderiv ℝ (fderiv ℝ A) z v w - fderiv ℝ A z v * fderiv ℝ A z w).trace := by
  let C := fderiv ℝ A z w
  let R : Mat →L[ℝ] Mat := LinearMap.toContinuousLinearMap (LinearMap.mulRight ℝ C)
  let D := fun p => fderiv ℝ A p w - R (A p)
  have d₀ : D z = 0 := by
    change C - A z * C = 0
    rw [hz, one_mul, sub_self]
  have hp : 0 < (A z).det := by simp [hz]
  have hl := logVol_regular (A z) hp
  have hd := h.differentiableAt (by simp)
  have hf := (h.fderiv_right (m := 1) (by simp)).differentiableAt_one
  have hD : DifferentiableAt ℝ D z :=
    (hf.clm_apply (differentiableAt_const w)).sub (R.differentiableAt.comp z hd)
  have hF : DifferentiableAt ℝ (fun p => fderiv ℝ logVol (A p)) z :=
    (hl.fderiv_right (m := 1) (by simp)).differentiableAt_one.comp z hd
  have eq : (fun p => fderiv ℝ (logVol ∘ A) p w) =ᶠ[𝓝 z]
      fun p => fderiv ℝ logVol (A p) (D p) + C.trace / 2 := by
    have h₁ : ContinuousAt (fun p => (A p).det) z :=
      (Matrix.contDiff_det (𝕜 := ℝ) (n := 1)).continuous.continuousAt.comp hd.continuousAt
    filter_upwards [h₁.eventually (lt_mem_nhds hp),
      (h.of_le (m := 1) (by simp)).eventually (by simp)] with p hpos hp'
    rw [fderiv_comp p ((logVol_regular _ hpos).differentiableAt (by simp))
      hp'.differentiableAt_one, ContinuousLinearMap.comp_apply]
    have he : fderiv ℝ logVol (A p) (R (A p)) = C.trace / 2 := by
      rw [logVol_derivative _ _ hpos]
      change ((A p)⁻¹ * (A p * C)).trace / 2 = _
      rw [Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hpos.ne')]
    unfold D
    rw [map_sub, he, sub_add_cancel]
    rfl
  have step : fderiv ℝ D z v =
      fderiv ℝ (fderiv ℝ A) z v w - fderiv ℝ A z v * fderiv ℝ A z w := by
    unfold D
    erw [fderiv_fun_sub (hf.clm_apply (differentiableAt_const w))
      (R.differentiableAt.comp z hd), (R.hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
    change fderiv ℝ (fun p => fderiv ℝ A p w) z v - R (fderiv ℝ A z v) = _
    exact congrArg (fun Y => Y - R (fderiv ℝ A z v)) (eval_two A z h v w)
  rw [← eval_two _ z (hl.comp z h) v w, eq.fderiv_eq, fderiv_add_const,
    ← step]
  erw [fderiv_clm_apply hF hD, d₀]
  simp only [map_zero, add_zero]
  change 2 * (fderiv ℝ logVol (A z) (fderiv ℝ D z v)) = _
  rw [logVol_derivative _ _ hp, hz]
  simp
  ring

end Calculation

section Entries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m : ℕ}
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

private def entry (i j : Fin m) : Mat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun Y => Y i j
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

private theorem entry_one (A : E → Mat) (i j : Fin m) (z : E)
    (h : DifferentiableAt ℝ A z) (v : E) :
    fderiv ℝ (fun p => A p i j) z v = fderiv ℝ A z v i j :=
  congrArg (fun L => L v) (((entry i j).hasFDerivAt.comp z h.hasFDerivAt).fderiv)

private theorem entry_two (A : E → Mat) (i j : Fin m) (z : E)
    (h : ContDiffAt ℝ ∞ A z) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun p => A p i j)) z v w =
      fderiv ℝ (fderiv ℝ A) z v w i j := by
  have hd : ContDiffAt ℝ ∞ (fun p => A p i j) z :=
    (entry i j).contDiff.contDiffAt.comp z h
  have he : (fun p => fderiv ℝ (fun q => A q i j) p w) =ᶠ[𝓝 z]
      (fun p => fderiv ℝ A p w i j) := by
    filter_upwards [(h.of_le (m := 1) (by simp)).eventually (by simp)] with p hp
    exact entry_one A i j p hp.differentiableAt_one w
  have hf := (h.fderiv_right (m := 1) (by simp)).differentiableAt_one
  rw [← eval_two _ _ hd v w, he.fderiv_eq]
  exact (entry_one _ i j z (hf.clm_apply (differentiableAt_const w)) v).trans
    (congrArg (fun Y => Y i j) (eval_two A z h v w))

end Entries

/-- Differentiate a direction after subtracting its product with
the current matrix. The residual vanishes at the contact point. -/
theorem native_log_hessian : nativeLogHessianContract := by
  intro E _ _ m A z h hz v w
  have he := twice_logVol A z h hz v w
  simp only [entry_two A _ _ z h, entry_one A _ _ z (h.differentiableAt (by simp))]
  rw [Matrix.trace_sub] at he
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] at he
  exact he

end DifferentialGeometry.PDE.RicciFlow
end
