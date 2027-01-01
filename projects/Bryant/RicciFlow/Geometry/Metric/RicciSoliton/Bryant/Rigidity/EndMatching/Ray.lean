/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.NormalChart
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.PolarChart
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Comparison.Differential

/-! # Exact radial identities along a transported angular ray -/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- Interior-point description of the source of a potential flow chart. -/
theorem source_iff (x : Euc 4) : x ∈ C.chart.source ↔ C.start < ‖x‖ := by rw [C.source_eq]; rfl

/-- The potential differential on the chart is the Euclidean radial covector. -/
theorem gradient_chart {x : Euc 4} (hx : x ∈ C.chart.source) (v : Euc 4) :
    g.inner (C.chart x) (gradFun g f (C.chart x)) (mfderiv I₄ I₄ C.chart x v) =
      ⟪‖x‖⁻¹ • x, v⟫_ℝ := by
  have he : (fun y => f (C.chart y)) =ᶠ[𝓝 x] norm := by
    filter_upwards [C.chart.open_source.mem_nhds hx] with y hy using C.potential_eq y hy
  rw [inner_gradFun]
  apply (mfderiv_comp_apply x (f.contMDiff.mdifferentiable (by simp) (C.chart x))
    (C.chart.mdifferentiableAt (by simp) hx) v).symm.trans
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (fun y => f (C.chart y)) x v = _
  rw [he.fderiv_eq,
    (hasFDerivAt_norm_of_pos (C.start_pos.trans ((C.source_iff x).mp hx))).fderiv]
  simp [real_inner_smul_left]

/-- The radial block and all its mixed products follow from the normal-transport equation. -/
theorem radial_inner {x : Euc 4} (hx : x ∈ C.chart.source) (v : Euc 4) :
    chartForm g C.chart x (‖x‖⁻¹ • x) v =
      (1 - metricScalarAt g (C.chart x))⁻¹ * ⟪‖x‖⁻¹ • x, v⟫_ℝ := by
  dsimp only [chartForm]
  erw [C.normal x hx, map_smul, smul_apply, smul_eq_mul]
  rw [C.gradient_chart hx v]

/-- Exact radial-angular orthogonality in the chosen Cartesian chart. -/
theorem mixed_zero {x : Euc 4} (hx : x ∈ C.chart.source) {v : Euc 4}
    (hv : ⟪x, v⟫_ℝ = 0) : chartForm g C.chart x x v = 0 := by
  have h := C.radial_inner hx v
  have hl : chartForm g C.chart x (‖x‖⁻¹ • x) v = ‖x‖⁻¹ * chartForm g C.chart x x v := by
    dsimp only [chartForm]
    erw [map_smul, map_smul, smul_apply, smul_eq_mul]
  rw [hl, real_inner_smul_left, hv, mul_zero, mul_zero] at h
  have hn := C.start_pos.trans ((C.source_iff x).mp hx)
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hn.ne')

private def interiorRadius (a s : ℝ) := a + 2 + (s - (a + 2)) * Real.smoothTransition (s - (a + 2))

private theorem interiorRadius_pos (a s : ℝ) : a < interiorRadius a s := by
  by_cases hs : s ≤ a + 2
  · simp [interiorRadius, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)]
  · dsimp [interiorRadius]
    have hp := Real.smoothTransition.nonneg (s - (a + 2))
    linarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hs)) hp]

private theorem interiorRadius_eq {a s : ℝ} (hs : a + 3 ≤ s) : interiorRadius a s = s := by
  rw [interiorRadius, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ s - (a + 2)), mul_one]
  ring

/-- The angular-basepoint scalar has a globally smooth extension agreeing on all
levels above start + 3. -/
def scalarProfile (s : ℝ) := C.rayScalar (interiorRadius C.start s)

theorem scalarProfile_smooth [T2Space M] : ContDiff ℝ ∞ C.scalarProfile := by
  have hr : ContDiff ℝ ∞ (interiorRadius C.start) := by
    unfold interiorRadius
    fun_prop (disch := exact Real.smoothTransition.contDiff)
  apply contDiff_iff_contDiffAt.mpr
  intro s
  have hx := C.ray_mem (interiorRadius_pos C.start s) norm_north
  have hc := C.chart.contMDiffOn.contMDiffAt (C.chart.open_source.mem_nhds hx)
  have hj : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ (fun t => interiorRadius C.start t • north) s :=
    ((hr.smul (contDiff_const (c := north))).contMDiff.contMDiffAt)
  exact ((metricScalar_smooth g).contMDiffAt.comp s (hc.comp s hj)).contDiffAt

theorem scalarProfile_eq {s : ℝ} (hs : C.start + 3 ≤ s) : C.scalarProfile s = C.rayScalar s := by
  rw [scalarProfile, interiorRadius_eq hs]

/-- The comparison error vanishes on the same ray used to define the scalar profile. -/
theorem difference_ray [T3Space M] {s : ℝ} (hs : C.start + 3 ≤ s) :
    BryantComparison.difference g f C.scalarProfile_smooth (C.chart (s • north)) = 0 := by
  rw [BryantComparison.difference_apply, C.potential_ray (by linarith) norm_north,
    C.scalarProfile_eq hs]
  exact sub_self _

end BryantBlueprint.NormalEndChart
