/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RadialDecay
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.CartesianConnectionJets

/-! # Radial covariant transport of level tangents

In the potential chart the derivative of a radially transported angular slot
is given by tangential Ricci and the angular derivative of normal speed.
We compute both components using the Koszul formula in fixed Cartesian coordinates.
-/

noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle

namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- Pairing the coordinate connection with a fixed vector recovers the Koszul covector. -/
theorem gram_coordinateConnection {x : E₄} (hx : x ∈ C.chart.source) (u v z : E₄) :
    C.gram x (coordinateConnection C.gram u v x) z =
      (1 / 2) * (fderiv ℝ C.gram x u v z + fderiv ℝ C.gram x v u z -
        fderiv ℝ C.gram x z u v) := by
  have h : C.gram x (coordinateConnection C.gram u v x) = koszulPair u v (fderiv ℝ C.gram x) :=
    ((C.gram_invertible hx).inverse_apply_eq.mp rfl).symm
  rw [h, koszulPair_apply, MetricKoszul.koszul_cov_apply]

/-- Differentiate the defining radial Gram identity, retaining the normal-speed
term when the test slot has nonzero radial component. -/
theorem gram_radial_slot_derivative {x : E₄} (hx : x ∈ C.chart.source) (hR : C.chartScalar x < 1)
    (v z : E₄) :
    (1 - C.chartScalar x) * (fderiv ℝ C.gram x v x z + C.gram x v z) -
      C.gram x x z * fderiv ℝ C.chartScalar x v = ⟪v, z⟫_ℝ := by
  have hG := ((C.gram_smooth.contDiffAt (C.chart.open_source.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt
  have hr := C.chartScalar_smoothAt ((C.source_iff x).mp hx)
  have hg := (hG.clm_apply (hasFDerivAt_id x)).clm_apply (hasFDerivAt_const z x)
  have hq := (hasFDerivAt_const (1 : ℝ) x).sub (hr.differentiableAt (by simp)).hasFDerivAt
  have hdot := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_const z x)
  have he : (fun y => C.gram y y z * (1 - C.chartScalar y)) =ᶠ[𝓝 x] fun y => ⟪y, z⟫_ℝ := by
    filter_upwards [C.chart.open_source.mem_nhds hx, hr.continuousAt (gt_mem_nhds hR)]
      with y hy hyR
    change C.chartScalar y < 1 at hyR
    rw [C.radial_gram hy]
    change (1 - C.chartScalar y)⁻¹ * _ * (1 - C.chartScalar y) = _
    field_simp [(sub_pos.mpr hyR).ne']
  have H := congrArg (fun L : E₄ →L[ℝ] ℝ => L v)
    ((hg.mul hq).unique (hdot.congr_of_eventuallyEq he))
  simp only [id_eq, zero_sub, smul_neg, Pi.sub_apply, ContinuousLinearMap.comp_zero,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.flip_add, add_apply, zero_add, smul_add,
    neg_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    zero_apply, fderivInnerCLM_apply, inner_zero_right] at H
  change -(C.gram x x z * _) + ((1-C.chartScalar x) * C.gram x v z +
    (1-C.chartScalar x) * fderiv ℝ C.gram x v x z) = _ at H
  linarith only [H]

/-- Tangential component of radial transport is the end Ricci tensor divided by
the squared normal speed. The scale factor is that of the Euler radial field. -/
theorem gram_radial_connection_tangent (hs : PositiveSolitonChart g f) {x : E₄}
    (hx : x ∈ C.chart.source) (hR : C.chartScalar x < 1) (v z : E₄)
    (hv : ⟪x, v⟫_ℝ = 0) (hz : ⟪x, z⟫_ℝ = 0) :
    C.gram x (coordinateConnection C.gram x v x + v) z =
      ‖x‖ * (1 - C.chartScalar x)⁻¹ * ricciTensor g (C.chart x)
        (mfderiv I₄ I₄ C.chart x v) (mfderiv I₄ I₄ C.chart x z) := by
  rw [map_add, add_apply, C.gram_coordinateConnection hx]
  have h₁ := C.radial_gram_derivative hx hR v z hz
  have h₂ := C.radial_gram_derivative hx hR z v hv
  rw [real_inner_comm v z, show C.gram x z v = C.gram x v z from g.symm _ _ _] at h₂
  have h₃ := C.gram_radial_evolution hs hx hR v z hv hz
  change _ = ‖x‖ * (1 - metricScalarAt g (C.chart x))⁻¹ * _
  linarith only [h₁, h₂, h₃]

/-- Radial component of transport of a level tangent: the angular derivative of
scalar curvature is the sole inhomogeneous term. -/
theorem gram_radial_connection_radial {x : E₄} (hx : x ∈ C.chart.source) (hR : C.chartScalar x < 1)
    (v : E₄) (hv : ⟪x, v⟫_ℝ = 0) :
    C.gram x (coordinateConnection C.gram x v x + v) x =
      ‖x‖ ^ 2 * fderiv ℝ C.chartScalar x v / (2 * (1 - C.chartScalar x) ^ 2) := by
  rw [map_add, add_apply, C.gram_coordinateConnection hx, C.gram_derivative_symm hx x v x]
  have h := C.gram_radial_slot_derivative hx hR v x
  have hzero : C.gram x v x = 0 := by
    rw [show C.gram x v x = C.gram x x v from g.symm _ _ _, C.radial_gram hx, hv, mul_zero]
  rw [hzero, add_zero, real_inner_comm x v, hv, C.radial_gram hx, real_inner_self_eq_norm_sq] at h
  rw [hzero]
  let b := 1 - C.chartScalar x
  have hb : 0 < b := sub_pos.mpr hR
  change b * fderiv ℝ C.gram x v x x - b⁻¹ * ‖x‖ ^ 2 * fderiv ℝ C.chartScalar x v = 0 at h
  change 1 / 2 * (_ + fderiv ℝ C.gram x v x x - _) + 0 = _ / (2 * b^2)
  field_simp [hb.ne'] at h ⊢
  linarith only [h]

end BryantBlueprint.NormalEndChart
