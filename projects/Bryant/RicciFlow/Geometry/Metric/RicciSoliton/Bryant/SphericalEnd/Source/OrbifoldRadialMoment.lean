/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldCenterQuadratic

import RicciFlow.Geometry.Flow.RicciFlow.ChartCutoff

/-! # Small-time localized distance moments at an arbitrary steady orbifold pole -/
noncomputable section
open Set Filter Metric MeasureTheory Manifold Bamler
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Laplacian
open BryantBlueprint BryantBlueprint.SphericalEnd
open scoped ENNReal NNReal Topology Manifold ContDiff
universe u v
namespace BryantOrbifold
variable {X : Type u} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}

/-- For every prescribed distortion greater than one the compact quadratic test
dominates squared physical distance up to this distortion near its true center. Its
generator at that center is exactly eight. -/
theorem RiemannianMetric.exists_center_distance_test (g : RiemannianMetric A) (f : SmoothFunction A)
    (hlen : ∀ x y, edist x y = g.lengthEDist x y) (p : X) {k : ℝ} (hk : 1 < k) :
    ∃ (φ : SmoothFunction A) (R : ℝ), 0 < R ∧ HasCompactSupport (φ : X → ℝ) ∧
      (∀ y, 0 ≤ φ y) ∧ φ p = 0 ∧ driftedHeatOperator g f φ p = 8 ∧
      ∀ y ∈ ball p R, (dist y p)^2 ≤ k^2 * φ y := by
  let c := A.chart p
  let q := g.centerQuadratic p
  obtain ⟨φ,hK,hφ,hg⟩ := A.exists_compact_test_of_chart_germ p q
    (g.centerQuadratic_nonneg p) (g.centerQuadratic_fiber p)
  have hz := hg.self_of_nhds
  have hp : φ p = 0 := by
    change φ (c.project c.origin) = (g.lift p).inner c.origin (0:V) (0:V) at hz
    rw [show c.project c.origin = p from A.center p] at hz
    exact hz.trans (((g.lift p).inner c.origin (0 : V)).map_zero)
  have hL : driftedHeatOperator g f φ p = 8 := by
    rw [← g.weightedLaplacian_centerQuadratic f p,
      ← steadyHeatOperator_eq_weighted (g.lift p) (f.lift p) q c.origin]
    have hl := laplacian_congr_of_eventuallyEq (LeviCivita (g.lift p)) (g.lift p)
      (φ.lift p).contMDiff.contMDiffAt q.contMDiff.contMDiffAt hg
    have hG := RicciFlow.Geometry.ChartCutoff.gradientFun_congr_of_eventuallyEq (g.lift p)
      ((φ.lift p).contMDiff.mdifferentiableAt (by simp))
      (q.contMDiff.mdifferentiableAt (by simp)) hg
    exact congrArg₂ (· + ·) hl (congrArg
      ((g.lift p).inner c.origin (gradFun (g.lift p) (f.lift p) c.origin)) hG)
  obtain ⟨U,hU,hfr⟩ := g.exists_chartEDist_centerNorm_nhds p hk
  have hev : ∀ᶠ y in 𝓝 p, (dist y p)^2 ≤ k^2 * φ y := by
    rw [← show c.project c.origin = p from A.center p, c.eventually_project_iff]
    filter_upwards [hU, hg] with z hzU hzφ
    have h₁ := (g.lengthEDist_le_chartEDist p z c.origin).trans
      (hfr z hzU c.origin (mem_of_mem_nhds hU)).1
    have hn : 0 ≤ g.centerNorm p z.val := Real.sqrt_nonneg _
    change g.lengthEDist (c.project z) (c.project c.origin) ≤ ENNReal.ofReal k *
      ENNReal.ofReal (g.centerNorm p (z.val - 0)) at h₁
    rw [sub_zero, ← hlen, edist_dist, ← ENNReal.ofReal_mul (zero_lt_one.trans hk).le] at h₁
    have h₂ := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (zero_lt_one.trans hk).le hn)).mp h₁
    have h₃ := mul_self_le_mul_self dist_nonneg h₂
    change φ (c.project z) = (g.lift p).inner c.origin z.val z.val at hzφ
    rw [hzφ, ← g.centerNorm_sq]
    nlinarith only [h₃]
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp hev
  exact ⟨φ,R,hR,hK,hφ,hp,hL,fun y hy => hsub hy⟩

variable [MeasurableSpace X] [BorelSpace X] {G : MetricFlow.{v} (Iio (0 : ℝ))}
  {e : SliceCoordinates X G} {d : Iio (0 : ℝ) → X → X → ℝ≥0∞}

/-- On a fixed orbifold ball the physical second distance moment is bounded by
`k²(8τ+Cτ²/2)` for every positive elapsed time. The constant works at every terminal
time, and the radius is independent of the first finite-time approximations. -/
theorem CylindricalModel.exists_local_distance_moment (H : CylindricalModel g f)
    (he : IsGeometricPresentation e d (SmoothOnLifts A) (fun _ => driftedHeatOperator g f))
    (p : X) {k : ℝ} (hk : 1 < k) :
    ∃ R > 0, ∃ C : ℝ≥0, ∀ (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)),
      let τ := (t : ℝ) - s
      (∫ y in ball p R, (dist y p)^2 ∂(backwardProbabilityIn e t p s : Measure X)) ≤
        k^2 * (8*τ + C * τ^2 / 2) := by
  obtain ⟨φ,R,hR,hK,hφ,hp,hL,hD⟩ := g.exists_center_distance_test f H.length p hk
  obtain ⟨C,hC⟩ := H.integral_test_le_generator_taylor he φ hK hφ
  refine ⟨R,hR,C,?_⟩
  intro t s
  let μ := (backwardProbabilityIn e t p s : Measure X)
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure
    (backwardProbabilityIn e t p s).toMeasure)
  have hi := φ.continuous.integrable_of_hasCompactSupport (μ := μ) hK
  have h₁ : IntegrableOn (fun y => (dist y p)^2) (ball p R) μ := by
    apply Integrable.of_bound (by fun_prop) (R^2)
    filter_upwards [ae_restrict_mem (μ := μ) isOpen_ball.measurableSet] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ dist_nonneg (mem_ball.mp hy).le 2
  have hcmp := setIntegral_mono_on h₁ (hi.const_mul (k^2)).integrableOn
    isOpen_ball.measurableSet hD
  have hall := setIntegral_le_integral (s := ball p R) hi (Eventually.of_forall hφ)
  have htail := hC t s p
  dsimp only at htail ⊢
  rw [hp, hL, zero_add, mul_comm _ (8 : ℝ)] at htail
  rw [integral_const_mul] at hcmp
  exact hcmp.trans (mul_le_mul_of_nonneg_left (hall.trans htail) (sq_nonneg _))

end BryantOrbifold
