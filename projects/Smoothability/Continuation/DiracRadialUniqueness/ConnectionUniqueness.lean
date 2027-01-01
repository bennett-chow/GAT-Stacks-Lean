import Continuation.DiracRadialUniqueness.RadialUniqueness
import Continuation.DeterminantCurvature.Chart.LocalCurvature

/-! Local uniqueness of weighted radial transport for genuine connection forms. -/
noncomputable section
open Filter
open scoped Topology ContDiff
namespace DifferentialGeometry.Geometry.Connection
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A C1 connection form, with a C1 scalar weight vanishing at the center, determines a
unique C1 radial solution germ from its center value. -/
theorem eventually_eq_of_connectionFormCovDeriv_radial
    {A : E → E →L[ℝ] F →L[ℝ] F} {b : E → ℝ} {u v : E → F}
    (hA : ContDiffAt ℝ 1 A 0) (hb : ContDiffAt ℝ 1 b 0) (hb₀ : b 0 = 0)
    (hu : ContDiffAt ℝ 1 u 0) (hv : ContDiffAt ℝ 1 v 0) (huv : u 0 = v 0)
    (hru : ∀ᶠ x in 𝓝 0, connectionFormCovDeriv A u x x + b x • u x = 0)
    (hrv : ∀ᶠ x in 𝓝 0, connectionFormCovDeriv A v x x + b x • v x = 0) :
    u =ᶠ[𝓝 0] v := by
  let C : E → F →L[ℝ] F := fun x => -(A x x + b x • ContinuousLinearMap.id ℝ F)
  have hC : ContDiffAt ℝ 1 C 0 :=
    ((hA.clm_apply contDiffAt_id).add (hb.smul contDiffAt_const)).neg
  have hC₀ : C 0 = 0 := by simp [C, hb₀]
  apply Analysis.eventually_eq_of_fderiv_radial_eq hu hv hC huv hC₀
  · filter_upwards [hru] with x hx
    change fderiv ℝ u x x + A x x (u x) + b x • u x = 0 at hx
    change fderiv ℝ u x x = -(A x x (u x) + b x • u x)
    exact eq_neg_iff_add_eq_zero.mpr (by simpa only [add_assoc] using hx)
  · filter_upwards [hrv] with x hx
    change fderiv ℝ v x x + A x x (v x) + b x • v x = 0 at hx
    change fderiv ℝ v x x = -(A x x (v x) + b x • v x)
    exact eq_neg_iff_add_eq_zero.mpr (by simpa only [add_assoc] using hx)

end DifferentialGeometry.Geometry.Connection
