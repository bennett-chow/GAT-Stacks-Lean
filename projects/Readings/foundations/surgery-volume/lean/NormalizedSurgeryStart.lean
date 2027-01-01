/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StageBallVolumeRatio
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.DeepContinuation
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SliverForwardComparison

/-!
# A uniform initial interval for the surgery induction

A unit curvature bound and one common lower bound for every unit ball give
constants uniform in the initial compact three-manifold. Intrinsic balls are
measured first in the initial metric and then in the actual evolving metric.
-/

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.NormalizedSurgeryStart

universe u

/-- One ratio works for all compact three-dimensional stages and all radii up to one. -/
theorem initial_ball_floor (w : ℝ) (hw : 0 < w) :
    ∃ c : ℝ, 0 < c ∧ ∀ {P : OrientedThreeStage.{u}} (g : P.Metric),
      (∀ z : P.Carrier, normSq0S g z 4 (metricRm04At g z) ≤ 1) →
      (∀ z : P.Carrier, ENNReal.ofReal w ≤
        riemannianVolumeMeasure ThreeModel P.Carrier g (riemannianBallOf g z 1)) →
      ∀ (x : P.Carrier) {r : ℝ}, 0 < r → r ≤ 1 →
        ENNReal.ofReal c * ENNReal.ofReal r ^ 3 ≤
          riemannianVolumeMeasure ThreeModel P.Carrier g (riemannianBallOf g x r) := by
  obtain ⟨a, ha, hratio⟩ := exists_riemannianVolumeMeasure_ball_ge_of_rm_le.{u}
  refine ⟨a * w, mul_pos ha hw, ?_⟩
  intro P g hrm hunit x r hr hr1
  have hball := hratio g x hr hr1 (fun z _ => by simpa using hrm z)
  calc
    ENNReal.ofReal (a * w) * ENNReal.ofReal r ^ 3 =
        ENNReal.ofReal (a * r ^ 3) * ENNReal.ofReal w := by
      rw [ENNReal.ofReal_mul ha.le, ENNReal.ofReal_mul ha.le, ENNReal.ofReal_pow hr.le]
      ring
    _ ≤ _ := (mul_le_mul' le_rfl (hunit x)).trans (by simpa using hball)

/-- A common lifespan before a singular endpoint, with bounds for both curvatures. -/
theorem early_curvature_and_endpoint {P : OrientedThreeStage.{u}} {s : ℝ}
    (G : P.IncomingSlab 0 s) (hinit : ∀ x : P.Carrier, G.riemannNorm 0 x ≤ 1) :
    (G.SingularEndpoint → 1 / 2592 < s) ∧
      ∀ t ∈ Ico (0 : ℝ) s, t ≤ 1 / 2592 → ∀ x : P.Carrier,
        G.riemannNorm t x ≤ 2 ∧ G.flow.scalar t x ≤ 18 := by
  have hbound {t : ℝ} (ht : t ∈ Ico (0 : ℝ) s) (hτ : t ≤ 1 / 2592) (x : P.Carrier) :
      G.riemannNorm t x ≤ 2 := by
    simpa only [mul_one] using G.riemannNorm_le_two_mul_of_forall_riemannNorm_le
      one_pos le_rfl ht.1 ht.2 (by linarith) hinit x
  constructor
  · intro hsing
    by_contra! hs
    obtain ⟨t, ht, x, hx⟩ := hsing 2 (by norm_num) 0 ⟨le_rfl, G.lt⟩
    exact (not_lt_of_ge (hbound ⟨ht.1.le, ht.2⟩ (ht.2.le.trans hs) x)) hx
  · intro t ht hτ x
    have hnorm := hbound ht hτ x
    refine ⟨hnorm, ?_⟩
    have hN : Real.sqrt (normSq0S (G.flow.base.metric t) x 4
        (metricRm04At (G.flow.base.metric t) x)) ≤ 2 := by
      rw [← metricRm04_apply]
      exact hnorm
    have hsc : |metricScalarAt (G.flow.base.metric t) x| ≤
        (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * 2 :=
      (scalar_abs_le_rm (G.flow.base.metric t) x).trans
        (mul_le_mul_of_nonneg_left hN (sq_nonneg _))
    change metricScalarAt _ x ≤ 18
    norm_num [ThreeSpace] at hsc
    exact (le_abs_self _).trans hsc


/-- The same positive constant controls every physical ball through a common initial time. -/
theorem evolving_ball_floor (w : ℝ) (hw : 0 < w) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {P : OrientedThreeStage.{u}} {s : ℝ} (G : P.IncomingSlab 0 s),
      (∀ z : P.Carrier, G.riemannNorm 0 z ≤ 1) →
      (∀ z : P.Carrier, ENNReal.ofReal w ≤ riemannianVolumeMeasure ThreeModel P.Carrier
        (G.flow.base.metric 0) (riemannianBallOf (G.flow.base.metric 0) z 1)) →
      ∀ t ∈ Ico (0 : ℝ) s, t ≤ 1 / 2592 → ∀ (x : P.Carrier) {r : ℝ}, 0 < r → r ≤ 1 →
        ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 ≤ riemannianVolumeMeasure ThreeModel P.Carrier
          (G.flow.base.metric t) (riemannianBallOf (G.flow.base.metric t) x r) := by
  obtain ⟨c, hc, hsmall⟩ := initial_ball_floor.{u} w hw
  refine ⟨c * Real.exp (-6), mul_pos hc (Real.exp_pos _), ?_⟩
  intro P s G hinit hunit t ht hτ x r hr hr1
  have he : 0 < Real.exp 1 := Real.exp_pos _
  have hρ : 0 < r / Real.exp 1 := div_pos hr he
  have hρle : r / Real.exp 1 ≤ 1 := (div_le_iff₀ he).mpr (by
    linarith [Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)])
  have h0sq (z : P.Carrier) : normSq0S (G.flow.base.metric 0) z 4
      (metricRm04At (G.flow.base.metric 0) z) ≤ 1 := by
    have hN : Real.sqrt (normSq0S (G.flow.base.metric 0) z 4
        (metricRm04At (G.flow.base.metric 0) z)) ≤ 1 := by
      rw [← metricRm04_apply]
      exact hinit z
    simpa only [one_pow] using (Real.sqrt_le_iff.mp hN).2
  have hfloor := hsmall (G.flow.base.metric 0) h0sq hunit x hρ hρle
  have hsq (u : ℝ) (hu : u ∈ Icc (0 : ℝ) t) (z : P.Carrier) :
      normSq0S (G.flow.base.metric u) z 4 (G.flow.base.rm04 u z) ≤ (2 : ℝ) ^ 2 := by
    exact G.normSq_rm_le_of_forall_riemannNorm_le one_pos le_rfl hu.1
      (hu.2.trans_lt ht.2) (by linarith [hu.2]) hinit z |>.trans_eq (by norm_num)
  have hmove := G.volume_riemannianBallOf_le_exp_three_mul_of_normSq_le
    le_rfl ht.1 le_rfl ht.2 (show (0 : ℝ) ≤ 2 by norm_num) hsq (by linarith) x hρ.le
  rw [mul_div_cancel₀ r he.ne'] at hmove
  have h := hfloor.trans hmove
  have hco : ENNReal.ofReal (Real.exp (-3)) *
      (ENNReal.ofReal c * ENNReal.ofReal (r / Real.exp 1) ^ 3) =
        ENNReal.ofReal (c * Real.exp (-6)) * ENNReal.ofReal r ^ 3 := by
    rw [← ENNReal.ofReal_pow hρ.le, ← ENNReal.ofReal_mul hc.le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_pow hr.le,
      ← ENNReal.ofReal_mul (mul_pos hc (Real.exp_pos _)).le]
    congr 1
    rw [div_pow, ← Real.exp_nat_mul]
    rw [show ((3 : ℕ) : ℝ) * 1 = 3 by norm_num, Real.exp_neg]
    rw [show Real.exp (-(6 : ℝ)) = (Real.exp 3 * Real.exp 3)⁻¹ by
      rw [← Real.exp_add, ← Real.exp_neg]; norm_num]
    field_simp
  rw [← hco]
  calc
    _ ≤ _ := mul_le_mul' le_rfl h
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      norm_num

section Model

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- The ball of fixed radius in a rescaled three-metric, measured in the original metric. -/
theorem fixed_radius_scaled_volume (g : SmoothRiemannianMetric ThreeModel M)
    (t : ℝ) (ht : 0 ≤ t) (x : M) (r : ℝ) :
    riemannianVolumeMeasure ThreeModel M (scaleMetric (1 + t) (by positivity) g)
        (riemannianBallOf (scaleMetric (1 + t) (by positivity) g) x r) =
      ENNReal.ofReal (Real.sqrt (1 + t)) ^ 3 * riemannianVolumeMeasure ThreeModel M g
        (riemannianBallOf g x (r / Real.sqrt (1 + t))) := by
  have h : 0 < 1 + t := by positivity
  have hball := edistBall_scale (1 + t) h g x (r / Real.sqrt (1 + t))
  rw [mul_div_cancel₀ r (Real.sqrt_pos.mpr h).ne'] at hball
  change riemannianBallOf (scaleMetric (1 + t) h g) x r =
    riemannianBallOf g x (r / Real.sqrt (1 + t)) at hball
  rw [volume_scale_apply, hball]
  simp [ThreeSpace]

end Model

end RicciFlow.NormalizedSurgeryStart

end
