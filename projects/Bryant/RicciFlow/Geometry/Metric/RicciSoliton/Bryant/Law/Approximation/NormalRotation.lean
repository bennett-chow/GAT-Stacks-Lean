/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.RotationLift
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.ScalarRotation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.SourceRound

/-! # Size and radial components of the transported rotations in a normal-flow chart

The vector field agrees with the transported round rotation outside a fixed compact
height range. The mixed radial-angular component of its Lie strain consequently
vanishes identically there. Its radial-radial component is a scalar-curvature
derivative, and the qualitative round limit gives the natural square-root size bound.
-/

noncomputable section
open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.Integral.DivergenceTheorem
namespace BryantBlueprint.NormalEndChart

local notation "E" => Euc 4
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : E → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  (C : NormalEndChart g f)
local notation "Vec" => Cₛ^∞⟮I₄; E, (TangentSpace I₄ : M → Type _)⟯

/-- The exact strain in every pair of pulled-back slots on the uncut exterior. -/
theorem lieDerivMetric_rotation_lift (A : E →L[ℝ] E) (U : Vec)
    (hU : ∀ y : E, C.start + 2 ≤ ‖y‖ → C.chartField U y = A y)
    {x : E} (hx : C.start + 2 < ‖x‖) (v w : E) :
    lieDerivMetric g U (C.chart x) (mfderiv I₄ I₄ C.chart x v) (mfderiv I₄ I₄ C.chart x w) =
      rotationStrainForm C.gram x A v w := by
  have hxs : x ∈ C.chart.source := (C.source_iff x).mpr (by linarith)
  have he : C.chartField U =ᶠ[𝓝 x] (fun y => A y) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact hU y hy.le
  rw [← C.cartesianStrain_chartField U hxs, rotationStrainForm_eq C.gram
    ((C.gram_smooth.contDiffAt (C.chart.open_source.mem_nhds hxs)).differentiableAt (by simp))]
  simp only [cartesianStrain, he.eq_of_nhds, he.fderiv_eq]

/-- Skewness eliminates all mixed radial-angular entries, before taking any limit. -/
theorem rotationStrainForm_radial_tangent (A : E →L[ℝ] E)
    (hA : ∀ a b, ⟪A a, b⟫_ℝ + ⟪a, A b⟫_ℝ = 0) {x : E} (hx : x ∈ C.chart.source)
    (hR : C.chartScalar x < 1) (w : E) (hw : ⟪x, w⟫_ℝ = 0) :
    rotationStrainForm C.gram x A (radialDirection x) w = 0 := by
  have hd := C.radial_gram_derivative hx hR (A x) w hw
  have h : rotationStrainForm C.gram x A x w = 0 := by
    rw [rotationStrainForm_apply, C.radial_gram hx]
    linear_combination hd + (1 - metricScalarAt g (C.chart x))⁻¹ * hA x w
  rw [radialDirection, map_smul, smul_apply, h, smul_zero]

/-- The two radial slots give exactly the derivative of scalar curvature under the
rotation divided by the square of the normal speed. -/
theorem rotationStrainForm_radial_self (A : E →L[ℝ] E) {x : E} (hx : x ∈ C.chart.source)
    (hR : C.chartScalar x < 1) (hA : ⟪x, A x⟫_ℝ = 0) :
    rotationStrainForm C.gram x A (radialDirection x) (radialDirection x) =
      fderiv ℝ C.chartScalar x (A x) / (1 - C.chartScalar x) ^ 2 := by
  apply (eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt hR)))).mpr
  rw [C.scalar_rotation_derivative A hx hR hA, mul_comm]

omit [T3Space M] in
/-- The round limit alone bounds the length squared of every lifted rotation by
a constant times the height, uniformly in its base point. -/
theorem UniformRoundLimit.rotation_length_sq {C : NormalEndChart g f} (h : C.UniformRoundLimit)
    (A : E →L[ℝ] E) (hA : ∀ a, ⟪a, A a⟫_ℝ = 0) :
    ∀ᶠ x in L∞, C.gram x (A x) (A x) ≤ 8 * ‖A‖ ^ 2 * ‖x‖ := by
  have hN : Tendsto (norm : E → ℝ) L∞ atTop := tendsto_comap
  filter_upwards [hN.eventually (h 1 zero_lt_one), hN.eventually (eventually_gt_atTop 0)]
    with x hx hx₀
  let θ := radialDirection x
  let t := A θ
  have hθ : ‖θ‖ = 1 := norm_radialDirection hx₀
  have hP : angularPart θ t = t := by simp [angularPart, t, hA θ]
  have hxt : ‖x‖ • θ = x := norm_smul_radialDirection hx₀
  have hAx : A x = ‖x‖ • t := (congrArg A hxt.symm).trans (A.map_smul _ _)
  have hxθ := (abs_le.mp (hx θ hθ t t)).2
  rw [angularForm, hP, hxt, real_inner_self_eq_norm_sq] at hxθ
  change ‖x‖ ^ 2 * C.gram x t t / (4 * ‖x‖) - ‖t‖ ^ 2 ≤ 1 * ‖t‖ * ‖t‖ at hxθ
  have hv : ‖x‖ ^ 2 * C.gram x t t ≤ 8 * ‖x‖ * ‖t‖ ^ 2 := by
    have h' : ‖x‖ ^ 2 * C.gram x t t / (4 * ‖x‖) ≤ 2 * ‖t‖ ^ 2 := by nlinarith [hxθ]
    have hb := (div_le_iff₀ (by positivity : 0 < 4 * ‖x‖)).mp h'
    nlinarith only [hb]
  have ht : ‖t‖ ≤ ‖A‖ := by simpa only [t, hθ, mul_one] using A.le_opNorm θ
  rw [hAx]
  simp only [map_smul, smul_apply, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg t]) ht)
    (show 0 ≤ 8 * ‖x‖ by positivity)]

end BryantBlueprint.NormalEndChart
