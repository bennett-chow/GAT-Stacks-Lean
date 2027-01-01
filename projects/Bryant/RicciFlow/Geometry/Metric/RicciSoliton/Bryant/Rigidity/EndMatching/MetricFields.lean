/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.AngularIntegration
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.ModelShellJets

/-! # Full Cartesian metric matching from its radial and angular blocks -/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "∞₄" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- The orthogonal projection onto the angular tangent space removes precisely the radial block. -/
theorem inner_angularParts {θ : Euc 4} (hθ : ‖θ‖ = 1) (v w : Euc 4) :
    ⟪angularPart θ v, angularPart θ w⟫_ℝ = ⟪v, w⟫_ℝ - ⟪θ, v⟫_ℝ * ⟪θ, w⟫_ℝ := by
  have hw : ⟪θ, angularPart θ w⟫_ℝ = 0 := inner_angularPart θ w hθ
  change ⟪v - ⟪θ, v⟫_ℝ • θ, angularPart θ w⟫_ℝ = _
  rw [inner_sub_left, real_inner_smul_left, hw, mul_zero, sub_zero]
  simp only [angularPart, inner_sub_right, real_inner_smul_right, real_inner_comm θ v]
  ring

/-- The two component errors reconstruct the exact Cartesian metric error. -/
theorem metric_difference_split (B a : ℝ → ℝ) (c : ℝ) {x : Euc 4} (hx : x ∈ C.chart.source)
    (v w : Euc 4) :
    let θ := radialDirection x
    chartForm g C.chart x v w - shellForm B a c x v w =
      ((1 - metricScalarAt g (C.chart x))⁻¹ - (1 - B (‖x‖ + c))⁻¹) *
        (⟪θ, v⟫_ℝ * ⟪θ, w⟫_ℝ) +
      (g.inner _ (C.tangentVector x v) (C.tangentVector x w) -
        (a (‖x‖ + c) / ‖x‖) ^ 2 * ⟪angularPart θ v, angularPart θ w⟫_ℝ) := by
  let θ := radialDirection x
  let A := (1 - metricScalarAt g (C.chart x))⁻¹
  have hθ := norm_radialDirection (C.start_pos.trans ((C.source_iff x).mp hx))
  have hr (z : Euc 4) : C.gram x θ z = A * ⟪θ, z⟫_ℝ := C.radial_inner hx z
  have ht : C.gram x (angularPart θ v) (angularPart θ w) =
      C.gram x v w - A * (⟪θ, v⟫_ℝ * ⟪θ, w⟫_ℝ) := by
    change C.gram x (v - ⟪θ, v⟫_ℝ • θ) (angularPart θ w) = _
    rw [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, hr, inner_angularPart θ w hθ,
      mul_zero, mul_zero, sub_zero]
    change C.gram x v (w - ⟪θ, w⟫_ℝ • θ) = _
    rw [map_sub, map_smul, smul_eq_mul, show C.gram x v θ = C.gram x θ v from g.symm _ _ _, hr]
    ring
  change C.gram x v w - ((1 - B (‖x‖ + c))⁻¹ * _ + _ * _) =
    (A - _) * (⟪θ, v⟫_ℝ * ⟪θ, w⟫_ℝ) +
      (C.gram x (angularPart θ v) (angularPart θ w) - _ * _)
  rw [ht, inner_angularParts hθ v w]
  dsimp only [θ, radialDirection]
  ring

/-- Scalar matching gives exponential matching of the radial inverse-speed coefficient. -/
theorem lapse_difference_value {B : ℝ → ℝ} (hB : ReferenceScalar B) {c : ℝ}
    (hsc : TailExp norm (fun x => metricScalarAt g (C.chart x) - B (‖x‖ + c))) :
    TailExp norm (fun x => (1 - metricScalarAt g (C.chart x))⁻¹ - (1 - B (‖x‖ + c))⁻¹) := by
  have hR₀ := C.chartScalar_zero hB hsc
  have hArg : Tendsto (fun x : Euc 4 => ‖x‖ + c) ∞₄ atTop :=
    tendsto_atTop_add_const_right _ c tendsto_comap
  have hB₀ := (tendsto_zero_of_mul_argument hB.leading).comp hArg
  apply hsc.of_norm_le_mul (K := 4) (by norm_num)
  filter_upwards [hR₀.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hB₀.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with x hx hz
  let R := metricScalarAt g (C.chart x)
  let Z := B (‖x‖ + c)
  have hR : 0 < 1 - R := by change R < 1 / 2 at hx; linarith
  have hZ : 0 < 1 - Z := by change Z < 1 / 2 at hz; linarith
  have hD : (1 - R)⁻¹ - (1 - Z)⁻¹ = (R - Z) * (1 - R)⁻¹ * (1 - Z)⁻¹ := by
    field_simp [hR.ne', hZ.ne']
    ring
  have hinv {z : ℝ} (hz : z < 1 / 2) : (1 - z)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith : 0 < 1 - z) (by norm_num)]
    linarith
  change |(1 - R)⁻¹ - (1 - Z)⁻¹| ≤ 4 * |R - Z|
  rw [hD, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hR), abs_of_pos (inv_pos.mpr hZ)]
  calc
    _ ≤ |R - Z| * 2 * 2 := by gcongr <;> exact hinv (by assumption)
    _ = _ := by ring

/-- Radial and angular estimates together give order-zero matching of the entire
metric in Cartesian coordinates. -/
theorem metric_phase_value {B a : ℝ → ℝ} (hB : ReferenceScalar B) {c : ℝ}
    (hsc : TailExp norm (fun x => metricScalarAt g (C.chart x) - B (‖x‖ + c))) (v w : Euc 4)
    (ht : TailExp norm (fun x => g.inner _ (C.tangentVector x v) (C.tangentVector x w) -
      (a (‖x‖ + c) / ‖x‖) ^ 2 *
        ⟪angularPart (radialDirection x) v, angularPart (radialDirection x) w⟫_ℝ)) :
    TailExp norm (fun x => chartForm g C.chart x v w - shellForm B a c x v w) := by
  have hL := C.lapse_difference_value hB hsc
  let L := fun x : Euc 4 => (1 - metricScalarAt g (C.chart x))⁻¹ - (1 - B (‖x‖ + c))⁻¹
  have hrad : TailExp norm (fun x => L x *
      (⟪radialDirection x, v⟫_ℝ * ⟪radialDirection x, w⟫_ℝ)) := by
    apply hL.of_norm_le_mul (K := 1 + ‖v‖ * ‖w‖) (by positivity)
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
    have hi (z : Euc 4) : |⟪radialDirection x, z⟫_ℝ| ≤ ‖z‖ := by
      simpa only [norm_radialDirection hx, one_mul] using
        abs_real_inner_le_norm (radialDirection x) z
    change |L x * _| ≤ _ * |L x|
    rw [abs_mul, abs_mul, mul_comm |L x|]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith only [mul_le_mul (hi v) (hi w) (abs_nonneg _) (norm_nonneg v)]
  apply (hrad.add ht).congr
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop C.start)] with x hx
  exact (C.metric_difference_split B a c ((C.source_iff x).mpr hx) v w).symm

/-- If the true pulled metric has polynomial jets, its individual scalar components do too. -/
theorem gram_component_polynomial [T2Space M] (hg : PolynomialJetGrowth C.gram) (v w : Euc 4) :
    PolynomialJetGrowth (fun x => chartForm g C.chart x v w) := by
  let L := ((ContinuousLinearMap.apply ℝ ℝ) w).comp
    ((ContinuousLinearMap.apply ℝ (Euc 4 →L[ℝ] ℝ)) v)
  apply hg.comp_linear_left L C.chart.open_source _ C.gram_smooth
  rw [C.source_eq]
  exact tendsto_comap.eventually (eventually_gt_atTop _)

/-- Cartesian interpolation upgrades the full metric error to every fixed jet order. -/
theorem shellJetDecay_metric_phase [T2Space M] {b fB B : ℝ → ℝ} (model : RadialModel b fB)
    (hB : ∀ r > 0, B (fB r) = RadialModel.radialScalar fB r) (hg : PolynomialJetGrowth C.gram)
    {c : ℝ} (v w : Euc 4) (hzero : TailExp norm (fun x => chartForm g C.chart x v w -
      shellForm B (RadialModel.sphereRadius b fB) c x v w)) :
    ShellJetDecay (fun x => chartForm g C.chart x v w -
      shellForm B (RadialModel.sphereRadius b fB) c x v w) := by
  let S := max C.start (1 - c)
  let U := {x : Euc 4 | S < ‖x‖}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hUt : U ∈ ∞₄ := tendsto_comap.eventually (eventually_gt_atTop S)
  have hsub : U ⊆ C.chart.source := fun x hx => (C.source_iff x).mpr ((le_max_left ..).trans_lt hx)
  have hs : 0 < S := C.start_pos.trans_le (le_max_left ..)
  have hc : 0 < S + c := by have := le_max_right C.start (1 - c); dsimp [S]; linarith
  let L := ((ContinuousLinearMap.apply ℝ ℝ) w).comp
    ((ContinuousLinearMap.apply ℝ (Euc 4 →L[ℝ] ℝ)) v)
  have hG : ContDiffOn ℝ ∞ (fun x => chartForm g C.chart x v w) U := by
    change ContDiffOn ℝ ∞ (L ∘ C.gram) U
    exact L.contDiff.comp_contDiffOn (C.gram_smooth.mono hsub)
  have hM := contDiffOn_shellForm hs hc (model.smooth_scalar hB) model.sphereRadius_smooth
    (fun z hz => ((model.referenceScalar hB).range_pos hz).2) v w
  have hpoly := PolynomialJetGrowth.sub_on hU hUt hG hM (C.gram_component_polynomial hg v w)
    (model.polynomial_shellForm hB c v w)
  exact shellJetDecay_of_interpolation (S := S) hzero (hG.sub hM) hpoly

end BryantBlueprint.NormalEndChart
