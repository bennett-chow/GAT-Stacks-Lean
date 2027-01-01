/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.RescaledCurvature
import DifferentialGeometry.Geometry.Metric.Tensor.Scaling

/-! # Curvature-normalized bounds in the original potential coordinate

A bound for the actual covariant curvature derivatives in the metric
`R(p) g` transfers to the end estimates by the upper bound for `f R`.
The constants can depend on the derivative order.
-/

open Set Filter Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Tensor

noncomputable section
namespace BryantBlueprint.NormalEndChart
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "L∞" => comap (norm : Cart → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [T2Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- Squared curvature-jet norm at one point under constant metric rescaling. -/
theorem curvature_normSq_rescale (g : SmoothRiemannianMetric I₄ M) (x : M)
    {a : ℝ} (ha : 0 < a) (k : ℕ) :
    let G := scaleMetric a ha g
    normSq0S G x (4 + k) (iterCov G 4 (metricRm04 G) k x) =
      normSq0S g x (4 + k) (iterCov g 4 (metricRm04 g) k x) / a ^ (2 + k) := by
  dsimp only
  rw [iterCov_metricRm04_scaleMetric, normSq0S_scale]
  change (a⁻¹) ^ (4 + k) * normSq0S g x (4+k) (a • _) = _
  rw [normSq0S_smul, inv_pow, pow_add, pow_add]
  field_simp [ha.ne']

/-- Uniform boundedness of each curvature jet at the centers of scalar-normalized
rescalings gives the potential-weighted bounds of the spherical-end theorem. -/
theorem scaledCurvatureEstimates_of_scalar_rescalings (C : NormalEndChart g f)
    (hpos : ∀ᶠ x in L∞, 0 < metricScalarAt g (C.chart x))
    (hlim : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x)) L∞ (𝓝 (3 / 2 : ℝ)))
    (hb : ∀ k : ℕ, ∃ K ≥ 0, ∀ᶠ x in L∞, ∀ h : 0 < metricScalarAt g (C.chart x),
      let G := scaleMetric (metricScalarAt g (C.chart x)) h g
      normSq0S G (C.chart x) (4 + k) (iterCov G 4 (metricRm04 G) k (C.chart x)) ≤ K) :
    C.ScaledCurvatureEstimates := by
  intro k
  obtain ⟨K, hK, hjet⟩ := hb k
  refine ⟨K * (2 : ℝ) ^ (2 + k), by positivity, ?_⟩
  filter_upwards [hpos, hjet, hlim.eventually_lt_const (by norm_num : (3 / 2 : ℝ) < 2),
    tendsto_comap.eventually_gt_atTop (0 : ℝ)] with x hx hj hscale hnorm
  let r := metricScalarAt g (C.chart x)
  have hr : 0 < r := hx
  have hj' := hj hx
  dsimp only at hj'
  rw [curvature_normSq_rescale] at hj'
  apply (le_div_iff₀ (pow_pos hnorm _)).mpr
  have hq := (div_le_iff₀ (pow_pos hr (2+k))).mp hj'
  calc _ ≤ (K * r ^ (2+k)) * ‖x‖ ^ (2+k) :=
        mul_le_mul_of_nonneg_right hq (pow_nonneg (norm_nonneg _) _)
       _ = K * (‖x‖ * r) ^ (2+k) := by rw [mul_pow]; ring
       _ ≤ K * 2 ^ (2+k) := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hr.le) hscale.le _) hK

end BryantBlueprint.NormalEndChart
