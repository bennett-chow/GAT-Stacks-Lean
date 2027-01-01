import Continuation.DiracGaugeTransform.GaugeTransform

/-! Identity, composition and inverse laws for genuine connection gauge changes. -/
noncomputable section
open scoped Topology ContDiff
namespace DifferentialGeometry.Geometry.Connection
variable {V D E F : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The identity frame leaves the original connection form unchanged. -/
@[simp] theorem gaugeTransformConnectionForm_refl (A : V → V →L[ℝ] E →L[ℝ] E) :
    gaugeTransformConnectionForm A (fun _ => ContinuousLinearEquiv.refl ℝ E) = A := by
  funext x
  apply ContinuousLinearMap.ext
  intro X
  apply ContinuousLinearMap.ext
  intro u
  simp

/-- Composing genuine changes of frame agrees with applying the two gauge changes in order. -/
theorem gaugeTransformConnectionForm_trans
    (A : V → V →L[ℝ] F →L[ℝ] F) {P : V → E ≃L[ℝ] F} {Q : V → D ≃L[ℝ] E} {x : V}
    (hP : DifferentiableAt ℝ (fun y => (P y).toContinuousLinearMap) x)
    (hQ : DifferentiableAt ℝ (fun y => (Q y).toContinuousLinearMap) x) :
    gaugeTransformConnectionForm (gaugeTransformConnectionForm A P) Q x =
      gaugeTransformConnectionForm A (fun y => (Q y).trans (P y)) x := by
  have hd := (hP.hasFDerivAt.clm_comp hQ.hasFDerivAt).fderiv
  have hdX (X : V) (u : D) :
      fderiv ℝ (fun y => ((Q y).trans (P y)).toContinuousLinearMap) x X u =
        P x (fderiv ℝ (fun y => (Q y).toContinuousLinearMap) x X u) +
          fderiv ℝ (fun y => (P y).toContinuousLinearMap) x X (Q x u) := by
    change fderiv ℝ (fun y => (P y).toContinuousLinearMap.comp
      (Q y).toContinuousLinearMap) x X u = _
    rw [hd]
    rfl
  apply ContinuousLinearMap.ext
  intro X
  apply ContinuousLinearMap.ext
  intro u
  simp only [gaugeTransformConnectionForm_apply, hdX]
  change (Q x).symm (_ + (P x).symm (_ + _)) = (Q x).symm ((P x).symm (_ + _))
  congr 1
  apply (P x).injective
  simp only [map_add, ContinuousLinearEquiv.apply_symm_apply]
  abel

/-- A genuine inverse change of frame recovers the original connection coefficients. -/
theorem gaugeTransformConnectionForm_symm [CompleteSpace E]
    (A : V → V →L[ℝ] F →L[ℝ] F) {P : V → E ≃L[ℝ] F} {x : V}
    (hP : DifferentiableAt ℝ (fun y => (P y).toContinuousLinearMap) x) :
    gaugeTransformConnectionForm (gaugeTransformConnectionForm A P)
      (fun y => (P y).symm) x = A x := by
  have hQ : DifferentiableAt ℝ (fun y => (P y).symm.toContinuousLinearMap) x := by
    simpa only [Function.comp_def, ContinuousLinearMap.inverse_equiv] using
      ((contDiffAt_map_inverse (n := 1) (P x)).differentiableAt (by norm_num)).comp x hP
  rw [gaugeTransformConnectionForm_trans A hP hQ]
  have heq : (fun y => (P y).symm.trans (P y)) =
      fun _ => ContinuousLinearEquiv.refl ℝ F := by
    funext y
    exact (P y).symm_trans_self
  rw [heq, gaugeTransformConnectionForm_refl]

end DifferentialGeometry.Geometry.Connection
