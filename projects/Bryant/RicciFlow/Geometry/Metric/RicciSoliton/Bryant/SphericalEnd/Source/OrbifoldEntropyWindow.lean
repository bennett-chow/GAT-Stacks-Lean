/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldRadialMoment
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldGaussianWindow
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldShortTimeMass

/-! # Simultaneous physical mass, moment and volume bounds on a single orbifold window -/
noncomputable section
open Set Filter Metric MeasureTheory Manifold Bamler Real
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow.Entropy
open BryantBlueprint BryantBlueprint.SphericalEnd
open scoped ENNReal NNReal Topology Manifold ContDiff
universe u v
namespace BryantOrbifold
variable {X : Type u} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}
  {G : MetricFlow.{v} (Iio (0 : ℝ))} {e : SliceCoordinates X G} {d : Iio (0 : ℝ) → X → X → ℝ≥0∞}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- At every genuine physical pole, one metric ball gives all three bounds entering the
localized entropy test. The variance scale and heat normalization are the ones on
the four-dimensional approximating Ricci flows. -/
theorem CylindricalModel.exists_entropy_window (H : CylindricalModel g f)
    (he : IsGeometricPresentation e d (SmoothOnLifts A) (fun _ => driftedHeatOperator g f))
    (p : X) {μ : Measure X} (hμ : g.HasVolume μ) {k c : ℝ} (hk : 1 < k)
    (hc : 1 / (Nat.card (A.chart p).group : ℝ) < c) :
    ∃ R > 0, ∃ B C : ℝ≥0, ∀ (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)),
      let τ := (t : ℝ) - s
      let ν := (backwardProbabilityIn e t p s : Measure X)
      let h (y : X) := (dist y p)^2 / (4*τ)
      1-B*τ ≤ ν.real (ball p R) ∧
      (∫ y in ball p R, h y ∂ν) ≤ k^2*(2+C*τ/8) ∧
      perelmanDensityPrefactor 4 τ * (∫ y in ball p R, exp (-h y) ∂μ) ≤ c := by
  obtain ⟨R₁,h₁,C,hC⟩ := H.exists_local_distance_moment he p hk
  obtain ⟨R₂,h₂,hv⟩ := g.exists_centerBall_gaussian_partition H.length p hμ hc
  let R := min R₁ R₂
  have hR : 0 < R := lt_min h₁ h₂
  obtain ⟨B,hB⟩ := H.exists_shortTime_mass_bound he p isOpen_ball (mem_ball_self hR)
  refine ⟨R, hR, B, C, ?_⟩
  intro t s
  let τ := (t : ℝ) - s
  let ν := (backwardProbabilityIn e t p s : Measure X)
  have ht : 0 < τ := sub_pos.mpr s.2
  have ha : 0 < 4*τ := by positivity
  have hr₁ : ball p R ⊆ ball p R₁ := ball_subset_ball (min_le_left ..)
  have hr₂ : ball p R ⊆ ball p R₂ := ball_subset_ball (min_le_right ..)
  refine ⟨hB t s, ?_, ?_⟩
  · have hi : IntegrableOn (fun y => (dist y p)^2) (ball p R₁) ν := by
      apply Integrable.of_bound (by fun_prop) (R₁^2)
      filter_upwards [ae_restrict_mem (μ := ν) isOpen_ball.measurableSet] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ dist_nonneg (mem_ball.mp hy).le 2
    have hK := setIntegral_mono_set hi (Eventually.of_forall (fun y => sq_nonneg (dist y p)))
      (Eventually.of_forall hr₁)
    have hm := hK.trans (hC t s)
    change (∫ y in ball p R, (dist y p)^2 / (4*τ) ∂ν) ≤ _
    rw [integral_div, div_le_iff₀ ha]
    change _ ≤ k^2*(8*τ+C*τ^2/2) at hm
    linarith only [hm]
  · let w (y : X) := exp (-(dist y p)^2 / (4*τ))
    have hZ₁ := lintegral_mono_set (μ := μ) (f := fun y => ENNReal.ofReal (w y)) hr₂
    have hZ := hZ₁.trans (hv (4*τ) ha)
    have hc₀ : 0 ≤ c := (div_nonneg zero_le_one (Nat.cast_nonneg _)).trans hc.le
    have hz := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hZ
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₀, ENNReal.toReal_ofReal (sq_nonneg _)] at hz
    have hi : (∫ y in ball p R, w y ∂μ) ≤ c * (π * (4*τ))^2 := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun y => (exp_pos _).le))
        (show AEStronglyMeasurable w _ from (by dsimp only [w]; fun_prop))]
      exact hz
    have he : perelmanDensityPrefactor 4 τ = ((4*π*τ)^2)⁻¹ := by
      change (4*π*τ)^(-((4 : ℕ) : ℝ)/2) = _
      rw [show -((4 : ℕ) : ℝ)/2 = -(2 : ℝ) by norm_num, rpow_neg (by positivity)]
      norm_num
    change perelmanDensityPrefactor 4 τ * (∫ y in ball p R, exp (-((dist y p)^2/(4*τ))) ∂μ) ≤ c
    simp_rw [← neg_div]
    rw [he]
    change ((4*π*τ)^2)⁻¹ * (∫ y in ball p R, w y ∂μ) ≤ c
    rw [inv_mul_le_iff₀ (by positivity : 0 < (4*π*τ)^2)]
    linarith only [hi]

end BryantOrbifold
