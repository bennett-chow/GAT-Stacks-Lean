/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.StableTensorDecay
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Decay.WeightedIntegrability
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.SmoothReduction

/-! # Law's weighted estimate for a symmetric solution on a spherical end

Proposition 3.5 supplies a single Ricci coefficient. Applying the polynomial and
exponential barriers of Law's Lemmas 3.3, 3.6 and 3.7 to that same correction gives
both the pointwise estimate on the end and the global integral on a smooth soliton.
-/

noncomputable section
open Filter Set Manifold MeasureTheory
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open BryantLaw
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "L∞" => comap (norm : Cart → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2

omit [T3Space M] in
/-- Natural powers of the squared tensor norm give every real decay order for
the tensor norm itself, as in the formulation of Law's Proposition 3.5. -/
theorem NormalEndChart.all_real_decay_of_squared_powers (C : NormalEndChart g f) (H : Two)
    (h : ∀ k : ℕ, Tendsto (fun x => ‖x‖ ^ k * normSq0S g (C.chart x) 2 (H (C.chart x)))
      L∞ (𝓝 0)) (a : ℝ) :
    Tendsto (fun x => ‖x‖ ^ a * √(normSq0S g (C.chart x) 2 (H (C.chart x)))) L∞ (𝓝 0) := by
  obtain ⟨k,hk⟩ := exists_nat_ge (a * 2)
  apply squeeze_zero' (.of_forall fun x => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.sqrt_nonneg _)) _ (by simpa only [Real.sqrt_zero] using (h k).sqrt)
  filter_upwards [tendsto_comap.eventually_ge_atTop (1 : ℝ)] with x hx
  let q := normSq0S g (C.chart x) 2 (H (C.chart x))
  have hq : 0 ≤ q := normSq0S_nonneg ..
  change ‖x‖ ^ a * √q ≤ √(‖x‖ ^ k * q)
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  rw [mul_pow, Real.sq_sqrt hq, ← Real.rpow_mul_natCast (norm_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ hq
  rw [← Real.rpow_natCast ‖x‖ k]
  exact Real.rpow_le_rpow_of_exponent_le hx (by simpa using hk)

/-- For every sufficiently large polynomial weight, the weighted square of the
same stationary tensor satisfies the exponential bound at every high level. -/
theorem NormalEndChart.exponential_estimate_of_rapid_decay (C : NormalEndChart g f)
    (hs : PositiveSolitonChart g f) (hc : C.ScaledCurvatureEstimates)
    (H : Two) (hH : SteadyStabilityEquation g (-f) H)
    (hrapid : ∀ k : ℕ, Tendsto (fun x => ‖x‖ ^ k * normSq0S g (C.chart x) 2 (H (C.chart x)))
      L∞ (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∃ B > 0, ∀ᶠ y : M in comap (f : M → ℝ) atTop,
      f y ^ (n + 2) * normSq0S g y 2 (H y) ≤ B * Real.exp (-f y) := by
  obtain ⟨K,S,hK⟩ := hc.potential_curvature_bound
  obtain ⟨m,hm⟩ := exists_nat_gt (1024 * K)
  filter_upwards [eventually_ge_atTop m] with n hn
  have hn' : (m : ℝ) ≤ n := by exact_mod_cast hn
  have hN : 1024 * K + 1 ≤ (n : ℝ) + 2 := by linarith
  let T := max (C.start + 1) (max S (2 * ((n : ℝ) + 2)^2))
  have hT : C.start < T := (lt_add_one _).trans_le (le_max_left ..)
  let F := f ^ (n + 2) * tensorSquare g H
  have hlim : Tendsto (F : M → ℝ) (comap (f : M → ℝ) atTop) (𝓝 0) := by
    apply C.tendsto_of_chart
    apply (hrapid (n + 2)).congr'
    filter_upwards [tendsto_comap.eventually_gt_atTop C.start] with x hx
    change _ = f (C.chart x) ^ (n + 2) * normSq0S g (C.chart x) 2 (H (C.chart x))
    rw [C.potential_eq x ((C.source_iff x).mpr hx)]
  have hsub (y : M) (hy : T < f y) : 0 ≤ weightedLaplacian g (-f) F y := by
    exact hs.weighted_tensorSquare_subharmonic hH n y
      (hK y ((le_max_left ..).trans ((le_max_right ..).trans hy.le))) hN
      ((le_max_right ..).trans ((le_max_right ..).trans hy.le))
  obtain ⟨B,hB,h⟩ := exists_exp_neg_bound_on_bands f.contMDiff.continuous F.contMDiff.continuous
    T (C.isCompact_band hT) hlim (fun _ hD y hy => hs.not_isLocalMax_sub_exp_neg F hD y (hsub y hy))
  exact ⟨B,hB,(tendsto_comap.eventually_ge_atTop T).mono h⟩

variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Law's Lemma 3.7 for an arbitrary symmetric stable tensor with half-power decay
on the four-dimensional smooth spherical end. One coefficient works in both conclusions. -/
theorem NormalEndChart.stable_tensor_weighted_modulo_ricci (C : NormalEndChart g f)
    (hs : NormalizedSmoothSoliton g f) (he : IntrinsicSphericalEndEstimates C)
    (H : Two) (hH : SteadyStabilityEquation g (-f) H)
    (hsym : ∀ y v w, H y (vec2 (I := I₄) v w) = H y (vec2 (I := I₄) w v))
    {D : ℝ} (hD : 0 ≤ D) (hdec : ∀ᶠ x in L∞,
      √(normSq0S g (C.chart x) 2 (H (C.chart x))) ≤ D * ‖x‖ ^ (-(1 / 2 : ℝ))) :
    ∃ c : ℝ, let V := correctedStrain g H c
      Integrable (fun y => Real.exp (f y) * normSq0S g y 2 (V y))
        (riemannianVolumeMeasure I₄ M g) ∧
      ∀ᶠ n : ℕ in atTop, ∃ B > 0, ∀ᶠ y : M in comap (f : M → ℝ) atTop,
        f y ^ (n + 2) * normSq0S g y 2 (V y) ≤ B * Real.exp (-f y) := by
  obtain ⟨c,hc⟩ := stable_tensor_rapid_decay_modulo_ricci C hs.toChart he.curvature
    he.uniform_round he.angular_jets he.scalar_leading H hH hsym hD hdec
  have hV := steadyStabilityEquation_correctedStrain hs.toChart.soliton hH c
  obtain ⟨B,hB,hvol⟩ := he.volume_growth
  exact ⟨c,C.integrable_stable_tensor_of_rapid_decay hs he.curvature _ hV hB hvol hc,
    C.exponential_estimate_of_rapid_decay hs.toChart he.curvature _ hV hc⟩

end BryantBlueprint
