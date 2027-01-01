import Continuation.DiracGaugeTransform.GaugeRegularity

/-! Curvature conjugacy, proved from the original covariant-derivative commutator. -/
noncomputable section
open Filter
open scoped Topology ContDiff
namespace DifferentialGeometry.Geometry.Connection
variable {V E F : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem covDeriv_congr_germ
    (A : V → V →L[ℝ] F →L[ℝ] F) {s t : V → F} {x : V}
    (h : s =ᶠ[𝓝 x] t) (X : V) :
    connectionFormCovDeriv A s X x = connectionFormCovDeriv A t X x := by
  simp only [connectionFormCovDeriv, h.fderiv_eq, h.self_of_nhds]

/-- The curvature of the genuine gauge-transformed connection is conjugate to the
original curvature, using the actual change of frame and its inverse. -/
theorem connectionFormCurvature_gaugeTransform [CompleteSpace E]
    {A : V → V →L[ℝ] F →L[ℝ] F} {P : V → E ≃L[ℝ] F} {x : V}
    (hA : DifferentiableAt ℝ A x)
    (hP : ContDiffAt ℝ 2 (fun y => (P y).toContinuousLinearMap) x)
    (X Y : V) (u : E) :
    connectionFormCurvature (gaugeTransformConnectionForm A P) x X Y u =
      (P x).symm (connectionFormCurvature A x X Y (P x u)) := by
  let G := gaugeTransformConnectionForm A P
  have hG := differentiableAt_gaugeTransformConnectionForm hA hP
  have hP₀ := hP.differentiableAt (by norm_num)
  have hPnear := (hP.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by norm_num)
  have hPu : ContDiffAt ℝ 2 (fun y => P y u) x := hP.clm_apply contDiffAt_const
  have hconst (Z : V) : connectionFormCovDeriv G (fun _ => u) Z =
      fun y => G y Z u := by
    funext y
    simp [connectionFormCovDeriv]
  have htrans (U Z : V) :
      connectionFormCovDeriv G (connectionFormCovDeriv G (fun _ => u) Z) U x =
        (P x).symm (connectionFormCovDeriv A
          (connectionFormCovDeriv A (fun y => P y u) Z) U x) := by
    have hd : DifferentiableAt ℝ (connectionFormCovDeriv G (fun _ => u) Z) x := by
      rw [hconst]
      exact (hG.clm_apply (differentiableAt_const Z)).clm_apply (differentiableAt_const u)
    rw [connectionFormCovDeriv_gaugeTransform hP₀ hd U]
    apply congrArg (P x).symm
    apply covDeriv_congr_germ
    filter_upwards [hPnear] with y hy
    rw [connectionFormCovDeriv_gaugeTransform (hy.differentiableAt (by norm_num))
      (differentiableAt_const u) Z]
    exact (P y).apply_symm_apply _
  calc
    connectionFormCurvature G x X Y u =
        connectionFormCovDeriv G (connectionFormCovDeriv G (fun _ => u) Y) X x -
          connectionFormCovDeriv G (connectionFormCovDeriv G (fun _ => u) X) Y x :=
      (connectionFormCovDeriv_commutator hG contDiffAt_const X Y).symm
    _ = (P x).symm (connectionFormCurvature A x X Y (P x u)) := by
      rw [htrans X Y, htrans Y X, ← map_sub,
        connectionFormCovDeriv_commutator hA hPu X Y]

end DifferentialGeometry.Geometry.Connection
