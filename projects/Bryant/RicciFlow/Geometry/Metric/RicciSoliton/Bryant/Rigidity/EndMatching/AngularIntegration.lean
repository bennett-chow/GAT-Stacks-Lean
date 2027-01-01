/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.AngularRatio
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.RadialTransport

/-! # Integration of the normalized angular metric from the round limit -/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "∞₄" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- Dimensionless difference of the normalized angular component from its round value. -/
def angularRatioError (a : ℝ → ℝ) (c : ℝ) (x v w : Euc 4) : ℝ :=
  let θ := radialDirection x
  C.angularForm ‖x‖ θ v w / shiftedRadiusSq a c ‖x‖ - ⟪angularPart θ v, angularPart θ w⟫_ℝ

omit [T3Space M] in
/-- For a fixed direction and pair of test vectors the normalized angular metric and the
squared model radius have the same round normalization. -/
theorem angular_ratio_limit (hround : C.RoundLimit)
    {b fB : ℝ → ℝ} (model : RadialModel b fB) (c : ℝ)
    (θ : Euc 4) (hθ : ‖θ‖ = 1) (v w : Euc 4) :
    Tendsto (fun s => C.angularForm s θ v w / shiftedRadiusSq (RadialModel.sphereRadius b fB) c s)
      atTop (𝓝 ⟪angularPart θ v, angularPart θ w⟫_ℝ) := by
  have hh := (hround θ hθ v w).div (model.shiftedRadiusSq_limit c) one_ne_zero
  rw [div_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  exact div_div_div_cancel_right₀ (by positivity : (4 : ℝ) * s ≠ 0) _ _

/-- Integrate the uniformly exponentially small angular derivative to the round limit.
Only pointwise convergence of the ratio is used to identify the integration constant. -/
theorem angularRatioError_value (hsol : PositiveSolitonChart g f) (hround : C.RoundLimit)
    {b fB B : ℝ → ℝ} (model : RadialModel b fB)
    (hB : ∀ r > 0, B (fB r) = RadialModel.radialScalar fB r)
    {c : ℝ} (hR : Tendsto (fun x => metricScalarAt g (C.chart x)) ∞₄ (𝓝 0))
    (v w : Euc 4) (hd : TailExp norm
      (fun x => C.angularRatioDerivative B (RadialModel.sphereRadius b fB) c x v w)) :
    TailExp norm (fun x => C.angularRatioError (RadialModel.sphereRadius b fB) c x v w) := by
  let a := RadialModel.sphereRadius b fB
  obtain ⟨K, hK, η, hη, T, hT⟩ := hd
  obtain ⟨P, hP⟩ := eventually_atTop.mp (eventually_comap.mp
    (hR.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (model.shiftedRadiusSq_bounds c)
  refine tailExp_iff_eventually.mpr ⟨K / η, div_pos hK hη, η, hη, ?_⟩
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop C.start),
    tendsto_comap.eventually (eventually_gt_atTop (-c)),
    tendsto_comap.eventually (eventually_ge_atTop P),
    tendsto_comap.eventually (eventually_ge_atTop J),
    tendsto_comap.eventually (eventually_gt_atTop T)] with x hxS hxc hxP hxJ hxT
  let θ := radialDirection x
  have hθ : ‖θ‖ = 1 := norm_radialDirection (C.start_pos.trans hxS)
  let V := fun r => C.angularForm r θ v w / shiftedRadiusSq a c r
  let V' := fun r : ℝ => C.angularRatioDerivative B a c (r • θ) v w
  have hrnorm {r : ℝ} (hr : ‖x‖ ≤ r) : ‖r • θ‖ = r := by
    simp [norm_smul, hθ, abs_of_pos ((C.start_pos.trans hxS).trans_le hr)]
  apply norm_sub_limit_le_exp_of_deriv_bound (V := V) (V' := V') hK.le hη
    (C.angular_ratio_limit hround model c θ hθ v w)
  · intro r hr
    have hR' : metricScalarAt g (C.chart (r • θ)) < 1 :=
      hP r (hxP.trans hr) (r • θ) (hrnorm hr)
    have hβ : 0 < shiftedRadiusSq a c r := lt_of_lt_of_le zero_lt_one (hJ r (hxJ.trans hr)).1
    exact C.hasDerivAt_angular_ratio hsol (hxS.trans_le hr) hθ v w hR' hβ.ne'
      (model.shiftedRadiusSq_derivative hB (by linarith))
  · intro r hr
    apply (hT (r • θ) (by rw [hrnorm hr]; exact hxT.trans_le hr)).trans_eq
    rw [hrnorm hr]

omit [T3Space M] in
/-- The angular Cartesian part of the metric has exponential agreement, since the
conversion from dimensionless ratio to Cartesian components is bounded. -/
theorem angularComponent_value {b fB : ℝ → ℝ} (model : RadialModel b fB) {c : ℝ}
    (v w : Euc 4)
    (hE : TailExp norm (fun x => C.angularRatioError (RadialModel.sphereRadius b fB) c x v w)) :
    TailExp norm (fun x => g.inner _ (C.tangentVector x v) (C.tangentVector x w) -
      (RadialModel.sphereRadius b fB (‖x‖ + c) / ‖x‖) ^ 2 *
        ⟪angularPart (radialDirection x) v, angularPart (radialDirection x) w⟫_ℝ) := by
  apply hE.of_norm_le_mul (K := 1) (by norm_num)
  filter_upwards [tendsto_comap.eventually (model.shiftedRadiusSq_bounds c),
    tendsto_comap.eventually (eventually_gt_atTop (0 : ℝ))] with x hb hx
  let s := ‖x‖
  let β := shiftedRadiusSq (RadialModel.sphereRadius b fB) c s
  let θ := radialDirection x
  let G := g.inner _ (C.tangentVector x v) (C.tangentVector x w)
  let I := ⟪angularPart θ v, angularPart θ w⟫_ℝ
  have hβ : 0 < β := zero_lt_one.trans_le hb.1
  have hβs : β / s ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hx)).mpr hb.2
  have he : C.angularRatioError (RadialModel.sphereRadius b fB) c x v w = s ^ 2 * G / β - I := by
    unfold angularRatioError angularForm
    dsimp only
    rw [norm_smul_radialDirection hx]
    rfl
  have hid : G - β / s ^ 2 * I = (β / s ^ 2) * (s ^ 2 * G / β - I) := by
    have hs' : s ≠ 0 := hx.ne'
    field_simp [hβ.ne', hs']
  change |G - (_ / s) ^ 2 * I| ≤ 1 * |C.angularRatioError _ c x v w|
  rw [div_pow]
  change |G - β / s ^ 2 * I| ≤ 1 * |C.angularRatioError _ c x v w|
  rw [hid, he, abs_mul, abs_of_nonneg (div_nonneg hβ.le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right hβs (abs_nonneg _)

end BryantBlueprint.NormalEndChart
