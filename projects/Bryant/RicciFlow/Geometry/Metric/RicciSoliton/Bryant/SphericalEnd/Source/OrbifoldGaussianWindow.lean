/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldBallDensity
import RicciFlow.MeasureTheory.Information.RadialGaussianComparison

/-! # Local Gaussian reference partitions at genuine orbifold centers -/
noncomputable section
open Set Metric Filter MeasureTheory Real
open DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Topology ENNReal
namespace BryantOrbifold.RiemannianMetric
variable {X : Type*} [MetricSpace X] {A : Atlas X} (g : RiemannianMetric A)
  (hlen : ∀ x y, edist x y = g.lengthEDist x y)
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

include hlen in
/-- On one small centered window, all ball volumes are bounded by the Euclidean
volumes times any coefficient strictly above the reciprocal isotropy order. -/
theorem exists_centerBall_volume_comparison (p : X) {μ : Measure X} (hμ : g.HasVolume μ)
    {c : ℝ} (hc : (1 : ℝ) / Nat.card (A.chart p).group < c) :
    ∃ R > 0, ∀ r ≤ R, μ (ball p r) ≤ ENNReal.ofReal c * MeasureTheory.volume (ball (0 : V) r) := by
  let : IsLocallyFiniteMeasure μ := hμ.locallyFinite
  let O := euclideanUnitBallVolume 4
  have hO : 0 < O.toReal := ENNReal.toReal_pos (euclideanUnitBallVolume_pos 4).ne'
    (euclideanUnitBallVolume_ne_top 4)
  have hlim := g.tendsto_centerBall_volume_ratio hlen p hμ
  have hc' : O.toReal / Nat.card (A.chart p).group < c * O.toReal := by
    simpa only [div_mul_eq_mul_div, one_mul] using mul_lt_mul_of_pos_right hc hO
  obtain ⟨δ, hδ, hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hlim.eventually_lt_const hc')
  obtain ⟨U, hp, hU, hfin⟩ := μ.exists_isOpen_measure_lt_top p
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  let R := min δ ε / 2
  have hR : 0 < R := half_pos (lt_min hδ hε)
  have hRδ : R < δ := (half_lt_self (lt_min hδ hε)).trans_le (min_le_left ..)
  have hRε : R < ε := (half_lt_self (lt_min hδ hε)).trans_le (min_le_right ..)
  refine ⟨R, hR, ?_⟩
  intro r hr
  by_cases h : 0 < r
  · have hV := hd (show r ∈ Ioo 0 δ from ⟨h, hr.trans_lt hRδ⟩)
    have hm : μ (ball p r) ≠ ⊤ :=
      ((measure_mono ((ball_subset_ball (hr.trans hRε.le)).trans he)).trans_lt hfin).ne
    have hpow : 0 < r ^ 4 := pow_pos h _
    have hz := (div_lt_iff₀ hpow).mp hV
    have hreal : (μ (ball p r)).toReal ≤ c * (r^4 * O.toReal) := by
      linarith only [hz, mul_right_comm c O.toReal (r^4)]
    have hc₀ := (div_nonneg zero_le_one (Nat.cast_nonneg _)).trans hc.le
    rw [MeasureTheory.volume.addHaar_ball_of_pos (0 : V) h, show Module.finrank ℝ V = 4 by simp]
    rw [← ENNReal.ofReal_toReal hm]
    convert ENNReal.ofReal_le_ofReal hreal using 1
    rw [ENNReal.ofReal_mul hc₀, ENNReal.ofReal_mul hpow.le,
      ENNReal.ofReal_toReal (euclideanUnitBallVolume_ne_top 4)]
    rfl
  · simp only [Metric.ball_eq_empty.mpr (not_lt.mp h), measure_empty, mul_zero, le_refl]

/-- Explicit normalization of the unweighted four-dimensional Gaussian partition. -/
private theorem lintegral_gaussian_four {a : ℝ} (ha : 0 < a) :
    (∫⁻ z : V, ENNReal.ofReal (exp (-(dist z 0)^2 / a)) ∂MeasureTheory.volume) =
      ENNReal.ofReal ((π * a)^2) := by
  let q (z : V) := exp (-(dist z 0)^2 / a)
  have hq (z : V) : q z = exp (-(1/a) * ‖z‖^2) := by
    dsimp only [q]
    rw [dist_zero_right]
    congr 1
    ring
  have hI : (∫ z : V, q z) = (π*a)^2 := by
    simp_rw [hq]
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (div_pos zero_lt_one ha)]
    norm_num [V, div_div_eq_mul_div]
  have hpos : (0:ℝ) < (π*a)^2 := by positivity
  have hqi : Integrable q MeasureTheory.volume := by
    by_contra h
    rw [integral_undef h] at hI
    exact hpos.ne hI
  change (∫⁻ z, ENNReal.ofReal (q z) ∂MeasureTheory.volume) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hqi (Eventually.of_forall fun z => (exp_pos _).le), hI]

include hlen in
/-- The same window controls every normalized squared-distance Gaussian of positive
variance. In particular the exceptional chart center costs its full isotropy order. -/
theorem exists_centerBall_gaussian_partition (p : X) {μ : Measure X} (hμ : g.HasVolume μ)
    {c : ℝ} (hc : (1 : ℝ) / Nat.card (A.chart p).group < c) :
    ∃ R > 0, ∀ a > 0, (∫⁻ x in ball p R, ENNReal.ofReal (exp (-(dist x p)^2 / a)) ∂μ) ≤
      ENNReal.ofReal c * ENNReal.ofReal ((π*a)^2) := by
  obtain ⟨R, hR, hh⟩ := g.exists_centerBall_volume_comparison hlen p hμ hc
  refine ⟨R, hR, fun a ha => ?_⟩
  simpa only [lintegral_gaussian_four ha] using
    μ.lintegral_gaussian_ball_le MeasureTheory.volume p (0 : V) ha (ENNReal.ofReal c) hh

end BryantOrbifold.RiemannianMetric
