/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscJacobianChange
import OriginalDiscPullbackSources

/-! # Holomorphic log volume in a fixed central frame -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- In one fixed real frame e on the projection chart the
Jacobian varies holomorphically. The corrected residual has
exactly the pulled Levi form of the original residual. -/
def nativeDiscLogVolumeContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (b e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (Z : E → E) (h : E → ℝ) (x : E) (G : E →L[ℝ] E →L[ℝ] ℝ),
    let K := fderiv ℂ Z x
    let H := Matrix.of (fun i j => G (b i) (b j))
    let B := Matrix.of (fun i j => G (K (e i)) (K (e j)))
    AnalyticAt ℂ Z x → ContDiffAt ℝ 2 h (Z x) → K.det ≠ 0 → H.det ≠ 0 →
    let J := fun w => (fderiv ℂ Z w).det
    let u := fun w => h (Z w) + (-4) * Real.log ‖J w‖ + -Real.log ((b.toMatrix e).det ^ 2)
    AnalyticAt ℂ J x ∧ ContDiffAt ℝ 2 u x ∧
      Real.log H.det + h (Z x) = Real.log B.det + u x ∧
      ∀ v, nativeDiscLevi u x v = nativeDiscLevi h (Z x) (K v)

private theorem analytic_jacobian {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (Z : E → E) (x : E)
    (hz : AnalyticAt ℂ Z x) : AnalyticAt ℂ (fun w => (fderiv ℂ Z w).det) x := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  let e := Module.finBasis ℂ E
  let J := (Module.End.toContinuousLinearMap (𝕜 := ℂ) E).symm.trans
    (LinearMap.toMatrixAlgEquiv e)
  have hdet (w : E) : (fderiv ℂ Z w).det = (J (fderiv ℂ Z w)).det :=
    (LinearMap.det_toMatrix e (fderiv ℂ Z w).toLinearMap).symm
  have ha (i j : Fin (Module.finrank ℂ E)) :
      AnalyticAt ℂ (fun w => J (fderiv ℂ Z w) i j) x := by
    let l : (E →L[ℂ] E) →ₗ[ℂ] ℂ :=
      { toFun := fun T => J T i j
        map_add' := by intros; rw [map_add]; rfl
        map_smul' := by intros; rw [map_smul]; rfl }
    exact (l.toContinuousLinearMap.analyticAt _).comp hz.fderiv
  simp_rw [hdet, Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul ?_
  exact Finset.analyticAt_fun_prod _ fun i _ => ha (σ i) i

/-- Only the log of the moving Jacobian needs a harmonicity
argument. The sign is negative since the pulled determinant
already contains the fourth power of its norm. -/
theorem native_disc_log_volume : nativeDiscLogVolumeContract := by
  intro E _ _ _ b e Z h x G K H B hz hh hk hn J u
  have hj : AnalyticAt ℂ J x := analytic_jacobian Z x hz
  obtain ⟨hu, hlevi⟩ := native_disc_correction Z h J x (-4)
    (-Real.log ((b.toMatrix e).det ^ 2)) hz.contDiffAt hh hj hk
  refine ⟨hj, hu, ?_, hlevi⟩
  obtain ⟨hb, he⟩ := native_disc_jacobian_change b e K G
  have hd := pow_ne_zero 4 (norm_ne_zero_iff.mpr hk)
  change B.det = H.det * ‖K.det‖ ^ 4 * (b.toMatrix e).det ^ 2 at he
  rw [he, Real.log_mul (mul_ne_zero hn hd) (pow_ne_zero 2 hb), Real.log_mul hn hd,
    Real.log_pow]
  change _ = _ + (h (Z x) + (-4) * Real.log ‖K.det‖ + -Real.log ((b.toMatrix e).det ^ 2))
  push_cast
  ring

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_log_volume))

end DifferentialGeometry.PDE.RicciFlow
end
