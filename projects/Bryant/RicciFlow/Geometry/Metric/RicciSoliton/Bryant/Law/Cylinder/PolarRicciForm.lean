/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MetricGermRicci
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.PolarReconstruction

/-! # The axial derivative of the angular metric in fixed Euclidean Ricci coordinates -/

noncomputable section
open Manifold Set Filter
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "Dir" => NormalEndChart.radialDirection
local notation "Tan" => NormalEndChart.polarTangent
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  {A : Tensor0SField (I := I₄) (M := M) ∞ 2} {K : Set Cart}

omit [T3Space M] in
theorem movingChart_tangential (C : NormalEndChart g f) {R t : ℝ} (hR : 0 < R)
    {q : ℝ × Cart} (hy : q.2 ≠ 0) (hs : C.start < movingHeight R t q.1) (v : Cart) :
    mfderiv I₄ I₄ (normalMovingChart C R t hR) (pointFromLogPolar q) (Tan q.2 v) =
      (movingHeight R t q.1 / Real.exp q.1) •
        mfderiv I₄ I₄ C.chart (movingHeight R t q.1 • Dir q.2) (Tan q.2 v) := by
  have hφ : logPolarMap R t (pointFromLogPolar q) ∈ C.chart.source := by
    rw [logPolarMap_at_polar hy]
    exact C.ray_mem hs (NormalEndChart.norm_radialDirection (norm_pos_iff.mpr hy))
  have hzero : pointFromLogPolar q ≠ 0 := norm_pos_iff.mp (by
    rw [norm_pointFromLogPolar hy]; exact Real.exp_pos _)
  have hx := (logPolarMap_contDiffAt R t hzero).differentiableAt (by simp)
  have hC := (C.chart.contMDiffOn.contMDiffAt (C.chart.open_source.mem_nhds hφ)).mdifferentiableAt
    (by simp)
  have he := (hC.hasMFDerivAt.comp (pointFromLogPolar q) hx.hasFDerivAt.hasMFDerivAt_model).mfderiv
  change mfderiv I₄ I₄ (C.chart ∘ logPolarMap R t) _ _ = _
  rw [he]
  change mfderiv I₄ I₄ C.chart (logPolarMap R t (pointFromLogPolar q))
    (fderiv ℝ (logPolarMap R t) (pointFromLogPolar q) (Tan q.2 v)) = _
  rw [logPolarMap_derivative_tangential hy v,logPolarMap_at_polar hy]
  exact (mfderiv I₄ I₄ C.chart _).map_smul _ _

theorem angularRicci_eq_germ (C : NormalEndChart g f) {R t : ℝ} (hR : 0 < R)
    (P : PullbackGerm (normalMovingChart C R t hR) (scaleMetric R⁻¹ (inv_pos.mpr hR) g) A K)
    {q : ℝ × Cart} (hy : q.2 ≠ 0) (hx : pointFromLogPolar q ∈ P.region) (v w : Cart) :
    C.angularRicciForm (movingHeight R t q.1) (Dir q.2) v w =
      (Real.exp q.1)^2 * ricciTensor P.metric (pointFromLogPolar q) (Tan q.2 v) (Tan q.2 w) := by
  have hs := ((normalMovingChart_source_iff C hR).mp (P.inside hx)).2
  rw [norm_pointFromLogPolar hy, Real.log_exp] at hs
  rw [P.ricci_apply hx, movingChart_tangential C hR hy hs, movingChart_tangential C hR hy hs]
  rw [normalMovingChart_apply, logPolarMap_at_polar hy]
  let x := C.chart (movingHeight R t q.1 • Dir q.2)
  let a := mfderiv I₄ I₄ C.chart (movingHeight R t q.1 • Dir q.2) (Tan q.2 v)
  let b := mfderiv I₄ I₄ C.chart (movingHeight R t q.1 • Dir q.2) (Tan q.2 w)
  have he (u w : TangentSpace I₄ x) :
      ricciTensor (scaleMetric R⁻¹ (inv_pos.mpr hR) g) x u w = ricciTensor g x u w := by
    rw [← metricRicciAt_apply_eq_ricciTensor, metricRicciAt_scaleMetric,
      metricRicciAt_apply_eq_ricciTensor]
  let s := movingHeight R t q.1
  change s^2 * ricciTensor g x a b =
    (Real.exp q.1)^2 * ricciTensor (scaleMetric R⁻¹ (inv_pos.mpr hR) g) x
      ((s / Real.exp q.1) • a) ((s / Real.exp q.1) • b)
  rw [he]
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp

end BryantLaw
