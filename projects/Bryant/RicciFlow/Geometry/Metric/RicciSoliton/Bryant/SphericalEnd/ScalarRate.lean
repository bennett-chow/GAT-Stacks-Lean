/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.RadialPowerRate
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.ScalarJetImprovement

/-! # Quantitative scalar asymptotics in the normal gauge

Eliminating the squared Ricci norm between Hamilton's scalar equation and the
squared Brendle tensor identity gives a radial equation for the reciprocal
scalar curvature. Its error is controlled by the improved scalar Hessian and
the squared deviation, both computed before fixing a round angular marking.
-/

noncomputable section
open Set Filter Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
namespace BryantBlueprint.NormalEndChart
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

private def reciprocalError (R D N : ℝ) :=
  ((D + (2 / 9) * N) / R ^ 2 + (2 / 9) * R * (1 + R)) / ((1 - R) * (1 + (2 / 3) * R))

private theorem radial_reciprocal_derivative (C : NormalEndChart g f)
    (hs : PositiveSolitonChart g f)
    {s : ℝ} (h : C.start < s) {θ : Euc 4} (hθ : ‖θ‖ = 1)
    (hu : metricScalarAt g (C.chart (s • θ)) < 1) :
    let p := C.chart (s • θ)
    let R : C^∞⟮I₄, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
    HasDerivAt (fun t : ℝ => (R (C.chart (t • θ)))⁻¹)
      (2 / 3 + reciprocalError (R p) (ΔG g R p) (normSq0S g p 2 (brendleDeviation g f p))) s := by
  intro p R
  have hpos : 0 < R p := hs.scalar_pos p
  have hspeed : 0 < 1 - R p := sub_pos.mpr hu
  have hX : gradFun g f p ≠ 0 := by
    intro hz
    have hh := hs.hamilton p
    rw [hz, map_zero] at hh
    change R p + 0 = 1 at hh
    linarith
  have hn := hs.normSq_brendleDeviation p hX
  have he := gradientRicciSoliton_weightedLaplacian_scalar hs.soliton p
  change weightedLaplacian g (-f) R p = _ at he
  rw [weightedLaplacian_apply, show gradFun g (⇑(-f)) p = -gradFun g f p from
    Connection.gradFun_neg g (f.contMDiff.mdifferentiable (by simp) p),
    map_neg, neg_apply, sub_neg_eq_add, g.symm p (gradFun g f p) (gradFun g R p),
    inner_gradFun, zero_mul, zero_sub] at he
  let d := mvfderiv I₄ (metricScalarAt g) p (gradFun g f p)
  let N := normSq0S g p 2 (brendleDeviation g f p)
  let A := normSq0S g p 2 (metricRicciAt g p)
  change ΔG g R p + d = -(2 * A) at he
  change N = 9 * A + (R p)^2 * ((R p)^2 - 3) - 3 * R p * d at hn
  apply ((C.ray_derivative R h hθ).inv hpos.ne').congr_deriv
  change -((1 - R p)⁻¹ * d) / (R p)^2 = 2 / 3 + reciprocalError (R p) (ΔG g R p) N
  unfold reciprocalError
  have hnz : 1 + 2 / 3 * R p ≠ 0 := by positivity
  field_simp [hpos.ne', hspeed.ne', hnz]
  nlinarith only [hn, he]

private theorem error_bound {s R D N w L J : ℝ} (hR : 0 < R)
    (hRhalf : R ≤ 1 / 2) (hmin : 1 ≤ s * R) (hN : 0 ≤ N)
    (hD : s ^ 2 * |D| ≤ L * w) (hd : s ^ 2 * N ≤ J * w) (hr : R ≤ 2 * w) :
    |reciprocalError R D N| ≤ (2 * L + 2 * J + 4) * w := by
  have hden : 1/2 ≤ (1 - R) * (1 + 2/3 * R) := by
    nlinarith only [hRhalf, mul_nonneg (by linarith : 0 ≤ 1 - R) hR.le]
  have hscale : 1 ≤ s ^ 2 * R ^ 2 := by
    rw [← mul_pow]; exact one_le_pow₀ hmin
  have hb (z : ℝ) (hz : 0 ≤ z) : z / R ^ 2 ≤ s ^ 2 * z := by
    rw [div_le_iff₀ (sq_pos_of_pos hR)]
    nlinarith only [mul_le_mul_of_nonneg_right hscale hz]
  have hJ := (hb N hN).trans hd
  have hL := (hb |D| (abs_nonneg _)).trans hD
  have hprod : |2 / 9 * R * (1 + R)| ≤ 2 * w := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hRhalf hR.le, hr, hR.le]
  have hN' : |2 / 9 * N / R ^ 2| ≤ J * w := by
    rw [abs_of_nonneg (by positivity), mul_div_assoc]
    linarith only [hJ, div_nonneg hN (sq_nonneg R)]
  have hD' : |D / R ^ 2| ≤ L * w := by simpa [abs_div, abs_of_nonneg (sq_nonneg R)] using hL
  have hnum := (abs_add_le (D / R^2 + 2/9*N / R^2) (2/9*R*(1+R))).trans
    (add_le_add ((abs_add_le ..).trans (add_le_add hD' hN')) hprod)
  unfold reciprocalError
  have hden₀ : 0 < (1 - R) * (1 + 2/3 * R) := by linarith only [hden]
  rw [abs_div, abs_of_pos hden₀, div_le_iff₀ hden₀, add_div]
  have htot := (abs_nonneg _).trans hnum
  have h₀ : 0 ≤ (2*L + 2*J + 4) * w := by linarith only [htot]
  nlinarith only [hnum, mul_le_mul_of_nonneg_left hden h₀]

/-- A uniform power rate for the scalar scale in the actual normal coordinates.
It is independent of the angular marking of the starting level. -/
theorem scalar_leading_power_rate (C : NormalEndChart g f) (hs : PositiveSolitonChart g f)
    (hf : C.CompactTailBands) (hc : C.ScaledCurvatureEstimates)
    (hR : Tendsto (fun x => metricScalarAt g (C.chart x)) L∞ (𝓝 0))
    (hlap : Tendsto (fun x => ΔG g ⟨metricScalarAt g, metricScalar_smooth g⟩ (C.chart x) /
      metricScalarAt g (C.chart x) ^ 2) L∞ (𝓝 0))
    (hric : Tendsto (fun x => normSq0S g (C.chart x) 2 (metricRicciAt g (C.chart x)) /
      metricScalarAt g (C.chart x) ^ 2) L∞ (𝓝 (1 / 3 : ℝ))) :
    ∃ B ≥ 0, ∀ᶠ x in L∞,
      |‖x‖ * metricScalarAt g (C.chart x) - 3 / 2| ≤ B * ‖x‖ ^ (-(1 / 8 : ℝ)) := by
  let R : C^∞⟮I₄, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
  let N (y : M) := normSq0S g y 2 (brendleDeviation g f y)
  let u (x : Euc 4) := (R (C.chart x))⁻¹
  let v (x : Euc 4) := 2/3 + reciprocalError (R (C.chart x)) (ΔG g R (C.chart x)) (N (C.chart x))
  have hsR := C.scalar_leading_of_cylindrical_curvature hs.soliton hR
    (Eventually.of_forall fun x => hs.scalar_pos (C.chart x)) hlap hric
  obtain ⟨J, hJ, hj⟩ := C.brendleDeviation_half_power_of_cylindrical_curvature hs hf hc hR hlap hric
  obtain ⟨K, hK, hk⟩ := C.scalar_hessian_decay_of_cylindrical_curvature hs hf hc hR hlap hric
  have hstart := tendsto_comap.eventually_gt_atTop (f := (norm : Euc 4 → ℝ)) C.start
  have hu : ∀ᶠ x in L∞, ContinuousAt u x :=
    hstart.mono fun x hx => (R.contMDiff.continuous.continuousAt.comp
      (C.chart.contMDiffOn.continuousOn.continuousAt
        (C.chart.open_source.mem_nhds ((C.source_iff x).mpr hx)))).inv₀ (hs.scalar_pos _).ne'
  have hhalf := hR.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)
  have hv : ∀ᶠ s : ℝ in atTop, ∀ θ : Euc 4, ‖θ‖ = 1 →
      HasDerivAt (fun t : ℝ => u (t • θ)) (v (s • θ)) s := by
    filter_upwards [eventually_gt_atTop C.start, eventually_comap.mp hhalf] with s hst hb
    intro θ hθ
    apply radial_reciprocal_derivative C hs hst hθ
    apply lt_trans (hb (s • θ) (by simp [norm_smul, hθ, abs_of_pos (C.start_pos.trans hst)]))
    norm_num
  have hlo := hsR.eventually_const_lt (by norm_num : (1 : ℝ) < 3/2)
  have hhi := hsR.eventually_lt_const (by norm_num : (3/2 : ℝ) < 2)
  have herr : ∃ D ≥ 0, ∀ᶠ x in L∞, |v x - 2/3| ≤ D * ‖x‖ ^ (-(1/8 : ℝ)) := by
    refine ⟨2*(2*K) + 2*J^2 + 4, by positivity, ?_⟩
    filter_upwards [tendsto_comap.eventually (eventually_comap.mp hj),
      tendsto_comap.eventually (eventually_comap.mp hk), hstart, hlo, hhi, hhalf,
      tendsto_comap.eventually (eventually_ge_atTop (1 : ℝ))] with x hT hH hxs hl hh hRs h₁
    let s := ‖x‖
    let y := C.chart x
    have hsp : 0 < s := C.start_pos.trans hxs
    have hpot : f y = s := C.potential_eq x ((C.source_iff x).mpr hxs)
    have hT' := hT y hpot
    have hH' := hH y hpot
    rw [hpot] at hT' hH'
    have hN : 0 ≤ N y := normSq0S_nonneg ..
    have hJ' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hT' 2
    rw [Real.sq_sqrt hN, mul_pow, ← Real.rpow_mul_natCast hsp.le] at hJ'
    have hK' := (abs_scalar_laplacian_le_hessian g y).trans
      (mul_le_mul_of_nonneg_left hH' zero_le_two)
    change |2/3 + reciprocalError (R y) (ΔG g R y) (N y) - 2/3| ≤ _
    rw [add_sub_cancel_left]
    apply error_bound (hs.scalar_pos y) hRs.le hl.le hN
    · have hmul := mul_le_mul_of_nonneg_left hK' (sq_nonneg s)
      apply hmul.trans_eq
      change s^2 * (2 * (K * s^(-(17/8 : ℝ)))) = 2*K * s^(-(1/8 : ℝ))
      calc
        _ = 2*K * (s^(2 : ℝ) * s^(-(17/8 : ℝ))) := by rw [Real.rpow_two]; ring
        _ = _ := by rw [← Real.rpow_add hsp]; norm_num
    · have hmul := mul_le_mul_of_nonneg_left hJ' (sq_nonneg s)
      change s^2 * N y ≤ J^2 * s^(-(1/8 : ℝ))
      apply hmul.trans
      rw [← Real.rpow_natCast s 2, mul_left_comm, ← Real.rpow_add hsp]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg J)
      exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)
    · have hlow := Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num : -(1 : ℝ) ≤ -(1/8 : ℝ))
      rw [Real.rpow_neg_one] at hlow
      have hb : R y ≤ 2 * s⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hsp, mul_comm]
        exact hh.le
      exact hb.trans (mul_le_mul_of_nonneg_left hlow zero_le_two)
  obtain ⟨B, hB, h⟩ := radial_primitive_power_bound (a := 1/8) (by norm_num) hu hv herr
  refine ⟨3 * B, by positivity, ?_⟩
  filter_upwards [h, hhi, hstart] with x hx hmax hxs
  let s := ‖x‖
  let z := R (C.chart x)
  have hsp : 0 < s := C.start_pos.trans hxs
  have hz : 0 < z := hs.scalar_pos _
  have heq : s*z - 3/2 = -(3/2*s*z) * (z⁻¹/s - 2/3) := by field_simp; ring
  change |s*z - 3/2| ≤ 3*B * s^(-(1/8 : ℝ))
  rw [heq, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 3/2*s*z)]
  change |z⁻¹/s - 2/3| ≤ B * s^(-(1/8 : ℝ)) at hx
  change s * z < 2 at hmax
  have hb := mul_le_mul (show 3/2*s*z ≤ 3 by linarith only [hmax]) hx (abs_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 3)
  exact hb.trans_eq (by ring)

end BryantBlueprint.NormalEndChart
