/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.PotentialTransport
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.RescaledJetBounds
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.PotentialDistance
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyPhysicalGauge
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MovingCurvatureNorms
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.PullbackScaling

/-! # End curvature on the canonical soliton blow-downs

The normalized Hamilton identity bounds the drift of a whole time-zero ball.
A ball of any fixed rescaled radius remains at heights proportional to the
initial scale until every fixed time strictly before the cylinder disappears.
The resulting curvature constants are independent of the radius of that ball.
-/

noncomputable section
open Filter Set Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Analysis.ODE
open scoped Topology Manifold ContDiff ENNReal
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  (C : NormalEndChart g f) (hs : PositiveSolitonChart g f)

include hs in
/-- On a sequence whose potential tends to infinity, the scalar normalization
of an arbitrary blow-down gives the same scale as the base potential. -/
theorem scale_asymptotics_of_scalar (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g
    (C.chart x)) (comap (norm : Euc 4 → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    {p : ℕ → M} (hp : Tendsto (fun n => f (p n)) atTop atTop)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hrR : Tendsto (fun n => r n * metricScalarAt g (p n)) atTop (𝓝 (3 / 2 : ℝ))) :
    Tendsto r atTop atTop ∧ Tendsto (fun n => f (p n) / r n) atTop (𝓝 1) := by
  let v n := C.chart.symm (p n)
  have hv : ∀ᶠ n in atTop, C.chart (v n) = p n ∧ ‖v n‖ = f (p n) := by
    filter_upwards [hp.eventually_gt_atTop C.start] with n hn
    have htar : p n ∈ C.chart.target := C.target_eq ▸ hn
    have he := C.chart.right_inv htar
    exact ⟨he, (C.potential_eq _ (C.chart.map_target htar)).symm.trans (congrArg f he)⟩
  have hv' : Tendsto v atTop (comap (norm : Euc 4 → ℝ) atTop) :=
    tendsto_comap_iff.mpr (hp.congr' (hv.mono fun _ h => h.2.symm))
  have hFR : Tendsto (fun n => f (p n) * metricScalarAt g (p n)) atTop (𝓝 (3 / 2 : ℝ)) :=
    (hscalar.comp hv').congr' (hv.mono fun _ h => congrArg₂ (· * ·) h.2 (congrArg _ h.1))
  have hratio : Tendsto (fun n => f (p n) / r n) atTop (𝓝 1) := by
    have hv := hFR.div hrR (by norm_num)
    rw [div_self (by norm_num : (3 / 2 : ℝ) ≠ 0)] at hv
    exact hv.congr fun n => mul_div_mul_right _ _ (hs.scalar_pos (p n)).ne'
  refine ⟨tendsto_atTop_mono' atTop ?_ (hp.atTop_div_const (by norm_num : (0 : ℝ) < 2)), hratio⟩
  filter_upwards [hratio.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with n hn
  change f (p n) / r n < 2 at hn
  have := (div_lt_iff₀ (hr n)).mp hn
  linarith

variable [SigmaCompactSpace M] [ConnectedSpace M]
  (hc : DifferentialGeometry.RiemannianMetricComplete g)

/-- The potential can decrease by at most the unscaled elapsed time. -/
private theorem orbit_height_lower (x : M) {s : ℝ} (h : 0 ≤ s) :
    f x - s ≤ f (canonicalFlowMap g (-f) 0 hc hs.soliton s x) := by
  let γ t := canonicalFlowMap g (-f) 0 hc hs.soliton t x
  have hγ : IsMIntegralCurve γ (fun p => gradFun g (-(f : M → ℝ)) p) :=
    curveAt_integralCurve _ _ x
  have hd (t : ℝ) : HasDerivAt (fun u => f (γ u) + u) (metricScalarAt g (γ t)) t := by
    simpa only [Pi.add_def, id_eq, sub_add_cancel] using!
      (BryantLaw.potential_hasDerivAt_on_orbit hs.toSteadySolitonEquations hγ t).add
        (hasDerivAt_id t)
  have hm := (monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv ▸ (hs.scalar_pos _).le)) h
  have hzero : γ 0 = x := congrFun (canonicalFlowMap_zero g (-f) 0 hc hs.soliton) x
  change f (γ 0) + 0 ≤ f (γ s) + s at hm
  rw [hzero] at hm
  exact sub_le_iff_le_add.mpr (by simpa only [add_zero] using hm)

/-- Uniform curvature derivatives on each complete initial ball for all
rescaled times in `[0,b]`. The constants for a fixed order and time endpoint
work for every fixed initial radius. -/
theorem curvature_on_canonical_blowdown_balls (hcurv : C.ScaledCurvatureEstimates)
    {p : ℕ → M} {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hrtop : Tendsto r atTop atTop)
    (hbase : Tendsto (fun n => f (p n) / r n) atTop (𝓝 1))
    {b : ℝ} (hb : b < 1) (j : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ D : ℝ, 0 ≤ D → ∀ᶠ n in atTop, ∀ t ∈ Icc 0 b,
      ∀ y ∈ riemannianClosedBallOf (scaleMetric (r n)⁻¹ (inv_pos.mpr (hr n)) g) (p n) D,
        curvDerivNorm j (scaleMetric (r n)⁻¹ (inv_pos.mpr (hr n))
          (canonicalMetricFamily g (-f) 0 hc hs.soliton (r n * t))) y ≤ K := by
  let a := (1-b)/4
  have ha : 0 < a := by dsimp [a]; linarith
  have hab : b+2*a < 1 := by dsimp [a]; linarith
  obtain ⟨K,hK,hbound⟩ := BryantLaw.eventually_rescaled_curvature C hcurv ha j
  refine ⟨K,hK,fun D hD => ?_⟩
  filter_upwards [hrtop.eventually hbound, hbase.eventually (lt_mem_nhds hab),
    (Real.tendsto_sqrt_atTop.comp hrtop).eventually_ge_atTop (D/a)] with n hn hn₀ hn₁
  intro t ht y hy
  let r₀ := r n
  have hp : 0 < r₀ := hr n
  have hroot : √r₀ ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have he : √r₀⁻¹ * (√r₀ * D) = D := by rw [Real.sqrt_inv]; field_simp
  rw [← he, riemannianClosedBallOf_scaleMetric] at hy
  have hd := (hs.potential_edist_le (p n) y).trans hy
  rw [edist_dist, Real.dist_eq, ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _) hD)]
    at hd
  have hheight := (abs_le.mp hd).2
  have hscale : D ≤ a * √r₀ := by
    change D / a ≤ √r₀ at hn₁
    simpa only [mul_comm] using (div_le_iff₀ ha).mp hn₁
  have hadd : √r₀ * D ≤ a * r₀ := by
    calc _ ≤ √r₀ * (a * √r₀) := mul_le_mul_of_nonneg_left hscale (Real.sqrt_nonneg _)
         _ = a * (√r₀)^2 := by ring
         _ = a * r₀ := by rw [Real.sq_sqrt hp.le]
  have hinit : (b+2*a) * r₀ < f (p n) := (lt_div_iff₀ hp).mp hn₀
  have htime : r₀ * t ≤ r₀ * b := mul_le_mul_of_nonneg_left ht.2 hp.le
  let Ψ := canonicalFlowDiffeomorph g (-f) 0 hc hs.soliton (r₀*t)
  have hl := orbit_height_lower hs hc y (mul_nonneg hp.le ht.1)
  have hyh : a * r₀ ≤ f (Ψ y) := by
    rw [show Ψ y = canonicalFlowMap g (-f) 0 hc hs.soliton (r₀*t) y from
      canonicalFlowDiffeomorph_apply ..]
    linarith only [hinit,hadd,hheight,htime,hl]
  have hj := hn hp (Ψ y) hyh
  rw [steady_canonical_metric_pullback g f hc hs.soliton,
    ← Diffeomorph.pullbackMetricCross_scaleMetric,
    Diffeomorph.pullbackMetricCross_eq_localPullMetric, curvDerivNorm_localPullMetric]
  simpa only [BryantLaw.covariantJetSize, curvDerivNorm, curvDerivNormSq,
    curvCovDeriv_normSq_eq, Ψ, r₀] using hj

end BryantBlueprint.SphericalEnd
