import Continuation.DiracGaugeTransform.GaugeCurvature
import Continuation.DiracRadialGauge.RadialCurvature

/-! A parallel radial frame determines the first jet of its genuine transformed connection. -/
noncomputable section
open Filter IndexTheory.Index
open scoped Topology ContDiff
namespace DifferentialGeometry.Geometry.Connection
variable {V E F : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Vanishing transformed coefficients are equivalent to parallelism of the actual frame. -/
theorem gaugeTransformConnectionForm_eq_zero_iff
    {A : V → V →L[ℝ] F →L[ℝ] F} {P : V → E ≃L[ℝ] F} {x : V}
    (hP : DifferentiableAt ℝ (fun y => (P y).toContinuousLinearMap) x) (X : V) :
    gaugeTransformConnectionForm A P x X = 0 ↔
      ∀ u : E, connectionFormCovDeriv A (fun y => P y u) X x = 0 := by
  have hconst (u : E) : gaugeTransformConnectionForm A P x X u =
      (P x).symm (connectionFormCovDeriv A (fun y => P y u) X x) := by
    have h := connectionFormCovDeriv_gaugeTransform (A := A) hP
      (differentiableAt_const u) X
    simpa [connectionFormCovDeriv] using h
  constructor
  · intro h u
    have hz : (P x).symm (connectionFormCovDeriv A (fun y => P y u) X x) = 0 := by
      rw [← hconst, h]
      rfl
    exact (P x).symm.injective (by simpa only [map_zero] using hz)
  · intro h
    apply ContinuousLinearMap.ext
    intro u
    rw [hconst, h u, map_zero]
    rfl

/-- The first connection jet in an actual parallel radial frame is half the conjugated
original curvature. The radial identity is derived from parallelism of this same frame. -/
theorem fderiv_gaugeTransformConnectionForm_of_radial_parallel [CompleteSpace E]
    {A : V → V →L[ℝ] F →L[ℝ] F} {P : V → E ≃L[ℝ] F}
    (hA : DifferentiableAt ℝ A 0)
    (hP : ContDiffAt ℝ 2 (fun y => (P y).toContinuousLinearMap) 0)
    (hpar : ∀ᶠ x in 𝓝 (0 : V),
      ∀ u : E, connectionFormCovDeriv A (fun y => P y u) x x = 0)
    (X Y : V) (u : E) :
    fderiv ℝ (gaugeTransformConnectionForm A P) 0 X Y u =
      (1 / 2 : ℝ) • (P 0).symm (connectionFormCurvature A 0 X Y (P 0 u)) := by
  have hPnear := (hP.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by norm_num)
  have hrad : ∀ᶠ x in 𝓝 (0 : V), gaugeTransformConnectionForm A P x x = 0 := by
    filter_upwards [hpar, hPnear] with x hx hPx
    exact (gaugeTransformConnectionForm_eq_zero_iff
      (hPx.differentiableAt (by norm_num)) x).mpr hx
  have h := fderiv_connectionForm_eq_half_curvature_of_radial
    (differentiableAt_gaugeTransformConnectionForm hA hP) hrad X Y
  have hu := congrArg (fun L : E →L[ℝ] E => L u) h
  simpa only [smul_apply, connectionFormCurvatureEnd_apply,
    connectionFormCurvature_gaugeTransform hA hP] using hu

end DifferentialGeometry.Geometry.Connection
