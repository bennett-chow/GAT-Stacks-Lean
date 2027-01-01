/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.DistributionMultiplier
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.RotationEquation

/-! # The corrected vector field minus its limiting rotation and radial constant -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace
namespace BryantBlueprint
local notation "E" => Euc 4
local notation "∞₄" => comap (norm : Euc 4 → ℝ) atTop

/-- The limiting angular field, together with a constant normal component in potential gauge. -/
def rotationWithRadialConstant (A : E →L[ℝ] E) (c : ℝ) (x : E) : E :=
  A x + c • radialDirection x

/-- Cartesian component of the difference between two vector fields. -/
def velocityDifferenceComponent (W V : E → E) (e : E) (x : E) : ℝ :=
  ⟪e, W x - V x⟫_ℝ

/-- The canonical limiting field itself has polynomial jets at all orders. -/
theorem exteriorPolynomial_rotationWithRadialConstant (A : E →L[ℝ] E) (c : ℝ) :
    ExteriorPolynomial (rotationWithRadialConstant A c) := by
  have hA := (ExteriorPolynomial.const A).clm_apply ExteriorPolynomial.id
  exact hA.add ((ExteriorPolynomial.const c).smul ExteriorPolynomial.radialDirection)

/-- Exact decomposition of the Cartesian error into the angular error scaled by the
potential and the error in its radial component. -/
theorem velocity_difference_split (W : E → E) (A : E →L[ℝ] E) (c : ℝ) {x : E}
    (hx : 0 < ‖x‖) : W x - rotationWithRadialConstant A c x =
      ‖x‖ • angularError W A x + (radialFieldAction W x - c) • radialDirection x := by
  have hr : ‖x‖ • radialDirection x = x := NormalEndChart.norm_smul_radialDirection hx
  simp only [rotationWithRadialConstant, angularError, angularField, smul_sub, smul_smul,
    ← mul_assoc, mul_inv_cancel₀ hx.ne', one_smul, one_mul, ← map_smul A, hr, sub_smul]
  abel

/-- The weak angular estimate and the weighted radial error give an order-one weak
estimate for each fixed Cartesian component of the entire velocity error. -/
theorem distribution_velocityDifference {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {W : E → E} (A : E →L[ℝ] E) (c : ℝ) (hW : ∀ᶠ x in ∞₄, ContDiffAt ℝ ∞ W x)
    (ha : ∀ e : E, ShellDistributionDecay μ norm (angularErrorComponent W A e) 1)
    (hv : WeightedShell μ (fun y => radialFieldAction W y - c)) (e : E) :
    ExteriorDistribution μ
      (velocityDifferenceComponent W (rotationWithRadialConstant A c) e) 1 := by
  have hp : ∀ᶠ x : E in ∞₄, 0 < ‖x‖ := tendsto_comap.eventually_gt_atTop 0
  have hn := ExteriorPolynomial.radialDirection.smooth
  have hang : ∀ᶠ x in ∞₄, ContDiffAt ℝ ∞ (angularErrorComponent W A e) x := by
    filter_upwards [hp, hW, hn] with x hxp hx hν
    exact (contDiffAt_const (c := e)).inner ℝ
      ((angularField_contDiffAt hxp hx).sub (A.contDiff.contDiffAt.comp x hν))
  have hvsm : ∀ᶠ x in ∞₄, ContDiffAt ℝ ∞ (fun y => radialFieldAction W y - c) x :=
    (hn.and hW).mono (fun _ h => (h.1.inner ℝ h.2).sub contDiffAt_const)
  have hrad := (ExteriorDistribution.of_weighted hv hvsm).weaken (by decide : 0 ≤ 1)
  have hcoef : ExteriorPolynomial (fun y : E => ⟪e, radialDirection y⟫_ℝ) :=
    (ExteriorPolynomial.const (innerSL ℝ e)).clm_apply ExteriorPolynomial.radialDirection
  have hA : ExteriorDistribution μ (angularErrorComponent W A e) 1 := ⟨hang, ha e⟩
  apply ((hA.mul_coeff ExteriorPolynomial.norm).add (hrad.mul_coeff hcoef)).congr
  filter_upwards [hp] with x hx
  unfold velocityDifferenceComponent
  rw [velocity_difference_split W A c hx, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]
  change _ + _ = ‖x‖ * angularErrorComponent W A e x + _
  ring

end BryantBlueprint
