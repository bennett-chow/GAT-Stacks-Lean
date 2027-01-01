import Continuation.DiracGaugeTransform.GaugeTransform

/-! Regularity of the actual change-of-frame formula. -/
noncomputable section
open scoped Topology ContDiff
namespace DifferentialGeometry.Geometry.Connection
variable {V E F : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A `Cⁿ⁺¹` genuine change of frame preserves `Cⁿ` connection coefficients. -/
theorem contDiffAt_gaugeTransformConnectionForm
    {A : V → V →L[ℝ] F →L[ℝ] F} {P : V → E ≃L[ℝ] F} {x : V} {n : ℕ∞ω}
    (hA : ContDiffAt ℝ n A x)
    (hP : ContDiffAt ℝ (n + 1) (fun y => (P y).toContinuousLinearMap) x) :
    ContDiffAt ℝ n (gaugeTransformConnectionForm A P) x := by
  have hP₀ := hP.of_le (show n ≤ n + 1 from le_self_add)
  have hQ : ContDiffAt ℝ n (fun y => (P y).symm.toContinuousLinearMap) x := by
    simpa only [Function.comp_def, ContinuousLinearMap.inverse_equiv] using
      (contDiffAt_map_inverse (P x)).comp x hP₀
  have hleft : ContDiffAt ℝ n
      (fun y => ContinuousLinearMap.compL ℝ E F E (P y).symm.toContinuousLinearMap) x :=
    contDiffAt_const.clm_apply hQ
  have hright : ContDiffAt ℝ n
      (fun y => (ContinuousLinearMap.compL ℝ E F F).flip (P y).toContinuousLinearMap) x :=
    contDiffAt_const.clm_apply hP₀
  exact hleft.clm_comp (hP.fderiv_right_succ.add (hright.clm_comp hA))

/-- Differentiability of transformed coefficients needs only differentiability of the original
coefficients at the point and two derivatives of the actual change of frame. -/
theorem differentiableAt_gaugeTransformConnectionForm
    {A : V → V →L[ℝ] F →L[ℝ] F} {P : V → E ≃L[ℝ] F} {x : V}
    (hA : DifferentiableAt ℝ A x)
    (hP : ContDiffAt ℝ 2 (fun y => (P y).toContinuousLinearMap) x) :
    DifferentiableAt ℝ (gaugeTransformConnectionForm A P) x := by
  have hP₀ := hP.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hQ : ContDiffAt ℝ 1 (fun y => (P y).symm.toContinuousLinearMap) x := by
    simpa only [Function.comp_def, ContinuousLinearMap.inverse_equiv] using
      (contDiffAt_map_inverse (P x)).comp x hP₀
  have hleft : ContDiffAt ℝ 1
      (fun y => ContinuousLinearMap.compL ℝ E F E (P y).symm.toContinuousLinearMap) x :=
    contDiffAt_const.clm_apply hQ
  have hright : ContDiffAt ℝ 1
      (fun y => (ContinuousLinearMap.compL ℝ E F F).flip (P y).toContinuousLinearMap) x :=
    contDiffAt_const.clm_apply hP₀
  exact (hleft.differentiableAt (by norm_num)).clm_comp
    (((hP.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).add
      ((hright.differentiableAt (by norm_num)).clm_comp hA))

end DifferentialGeometry.Geometry.Connection
