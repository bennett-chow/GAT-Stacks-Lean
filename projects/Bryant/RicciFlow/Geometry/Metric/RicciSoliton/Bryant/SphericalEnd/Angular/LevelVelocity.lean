/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Convergence.PullbackRicci
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.LevelConvergence
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.CovariantTwoTensor

/-! # The velocity tensor of the normalized level metric

At regular heights the speed is the actual pulled-back Ricci tensor divided
by twice the height and the squared normal speed, minus the metric divided
by the height. The logarithmic derivative bound gives an estimate for the
Hilbert–Schmidt norm of the whole speed tensor.
-/

noncomputable section
open Set Filter Manifold Metric
open scoped ContDiff Manifold Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.RSTensor
namespace BryantBlueprint.NormalEndChart
local notation "V" => Euc 4
local notation "I₄" => 𝓘(ℝ, V)
local notation "S" => sphere (0 : V) 1
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

private theorem projected_tangent (q : S) (v : TangentSpace (𝓡 3) q) :
    angularPart (q : V) (dIncl (n := 3) q v) = dIncl (n := 3) q v := by
  have hm : ⟪(q : V), dIncl (n := 3) q v⟫_ℝ = 0 := by
    rw [← dInclEquiv_coe (n := 3) q]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (dInclEquiv (n := 3) q v).property
  simp [angularPart, hm]

omit [T3Space M] in
private theorem angular_pair_eq {s : ℝ} (h : C.start < s) (q : S) (v w : TangentSpace (𝓡 3) q) :
    C.angularForm s (q : V) (dIncl (n := 3) q v) (dIncl (n := 3) q w) / (4*s) =
      (C.normalizedLevelMetric s).inner q v w := by
  rw [C.normalizedLevelMetric_inner h, angularForm, projected_tangent, projected_tangent]
  change s^2 * C.gram _ _ _ / (4*s) = _
  field_simp [(C.start_pos.trans h).ne']

/-- Smooth two-tensor on the fixed sphere at each height, with zero extension
outside the domain of the normal evolution. -/
def levelMetricVelocity (s : ℝ) : Tensor0SField (I := 𝓡 3) (M := S) (n := ∞) 2 := by
  classical
  by_cases h : C.start < s ∧ ∀ q : S, metricScalarAt g (C.levelSphereMap s q) < 1
  · let a : C^∞⟮𝓡 3, S; ℝ⟯ := ⟨fun q => (2 * s * (1 - metricScalarAt g (C.levelSphereMap s q)))⁻¹,
      (contMDiff_const.mul (contMDiff_const.sub
        ((metricScalar_smooth g).comp (C.levelSphereMap_smooth h.1)))).inv₀ fun q =>
          (mul_pos (mul_pos (by norm_num) (C.start_pos.trans h.1)) (sub_pos.mpr (h.2 q))).ne'⟩
    exact tensor0SFieldSmulByFun ∞ (a : S → ℝ) a.contMDiff
      (pullbackRicciField (C.levelSphereMap s) (C.levelSphereMap_smooth h.1) g) -
      s⁻¹ • metricTensorField (C.normalizedLevelMetric s)
  · exact 0

theorem levelMetricVelocity_apply {s : ℝ} (h : C.start < s)
    (hR : ∀ q : S, metricScalarAt g (C.levelSphereMap s q) < 1)
    (q : S) (v w : TangentSpace (𝓡 3) q) :
    let F := C.levelSphereMap s
    let R := metricScalarAt g (F q)
    C.levelMetricVelocity s q (vec2 (I := 𝓡 3) v w) =
      (2 * s * (1 - R))⁻¹ * ricciTensor g (F q) (mfderiv (𝓡 3) I₄ F q v) (mfderiv (𝓡 3) I₄ F q w) -
        s⁻¹ * (C.normalizedLevelMetric s).inner q v w := by
  classical
  simp only [levelMetricVelocity, dite_eq_left (And.intro h hR)]
  change _ * pullbackRicciField (C.levelSphereMap s) (C.levelSphereMap_smooth h) g q
    (vec2 (I := 𝓡 3) v w) - _ * metricTensorField (C.normalizedLevelMetric s) q (vec2 v w) = _
  rw [pullbackRicciField_apply, metricTensorField_apply]
  rfl

/-- The tensor is the time derivative of every actual bilinear metric evaluation. -/
theorem hasDerivAt_normalizedLevelMetric (hs : PositiveSolitonChart g f) {s : ℝ} (h : C.start < s)
    (hR : ∀ q : S, metricScalarAt g (C.levelSphereMap s q) < 1)
    (q : S) (v w : TangentSpace (𝓡 3) q) :
    HasDerivAt (fun t => (C.normalizedLevelMetric t).inner q v w)
      (C.levelMetricVelocity s q (vec2 (I := 𝓡 3) v w)) s := by
  let X := dIncl (n := 3) q v
  let Y := dIncl (n := 3) q w
  have hd := C.hasDerivAt_normalized_angularForm hs h (norm_eq_of_mem_sphere q) X Y (hR q)
  have ht := hd.congr_of_eventuallyEq ((lt_mem_nhds h).mono fun t ht =>
    (C.angular_pair_eq ht q v w).symm)
  apply ht.congr_deriv
  rw [C.levelMetricVelocity_apply h hR]
  unfold angularEvolutionDefect angularRicciForm
  dsimp only [X, Y]
  rw [projected_tangent, projected_tangent, ← C.angular_pair_eq h,
    C.dlevelSphereMap h, C.dlevelSphereMap h]
  have hspeed : 0 < 1 - metricScalarAt g (C.levelSphereMap s q) := sub_pos.mpr (hR q)
  change 0 < 1 - metricScalarAt g (C.chart (s • (q : V))) at hspeed
  unfold levelSphereMap
  set_option backward.isDefEq.respectTransparency false in
    try simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp [(C.start_pos.trans h).ne', hspeed.ne']
  ring

end BryantBlueprint.NormalEndChart
