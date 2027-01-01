/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Comparison.Volume.CompactSmallBall
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.CompactBall
import DifferentialGeometry.Geometry.Comparison.Volume.HyperbolicGrowth
import DifferentialGeometry.Geometry.Curvature.Bounds.RicciOperatorNorm
import RicciFlow.Geometry.Curvature.Bounds.RicciNorm
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-!
# Uniform ball-volume bounds on a compact Riemannian manifold

The supplied smooth metric produces positive upper and lower coefficients
before every center and every positive radius in a fixed finite horizon.
All positive dimensions are included. Compact Bishop comparison supplies
the upper bound; actual small-ball volume and monotonicity supply the lower
bound. No connectedness, curvature or doubling hypothesis is required.
-/

set_option autoImplicit false
noncomputable section
open Bundle Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Geometry.Comparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem exists_uniform_bishop_parameter (g : SmoothRiemannianMetric I M) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ (x : M) (v : TangentSpace I x),
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) * g.inner x v v ≤
        ricciTensor g x v v := by
  obtain ⟨K, _, hbound⟩ := exists_rm04_bound g
  have hn : 1 ≤ Module.finrank ℝ E :=
    Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hnR : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  refine ⟨Real.sqrt (Real.sqrt K), Real.sqrt_nonneg _, ?_⟩
  intro x v
  have hnorm : Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤ Real.sqrt K := by
    apply Real.sqrt_le_sqrt
    simpa only [metricRm04_apply] using hbound x
  have hv : 0 ≤ g.inner x v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (g.pos x v hv).le
  have hric := (RicciFlow.Geometry.Curvature.abs_ricciTensor_le_pred_mul_rmNorm
    g x v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnorm (sub_nonneg.mpr hnR)) hv)
  have hlower := (abs_le.mp hric).1
  simpa only [Real.sq_sqrt (Real.sqrt_nonneg K), Nat.cast_sub hn,
    Nat.cast_one, neg_mul] using hlower

private theorem ball_volume_le_model (g : SmoothRiemannianMetric I M)
    (x : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hRic : ∀ (y : M) (v : TangentSpace I y),
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) * g.inner y v v ≤
        ricciTensor g y v v) :
    riemannianVolumeMeasure I M g (riemannianBallOf g x r) ≤
      ENNReal.ofReal (modelVolume (-(q ^ 2)) (Module.finrank ℝ E) r) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  have hEnorm : IsMetricNorm (I := I) g :=
    fun y v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g y v
  have hcpt : IsCompact (Metric.closedEBall x (ENNReal.ofReal r)) :=
    Metric.isClosed_closedEBall.isCompact
  have h := riemannianVolumeMeasure_ball_le_hyperbolic_of_isCompact_closedEBall
    g hEnorm x hq hr hcpt (fun y v _ => hRic y v)
  rw [← ofReal_modelVolume_neg_sq q r (Module.finrank ℝ E)
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)) hq] at h
  simpa only [riemannianBallOf, riemannianEDistOf] using h

private theorem exists_uniform_ball_volume_upper (g : SmoothRiemannianMetric I M)
    (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : M) (r : ℝ), 0 < r → r ≤ R →
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g x r) ≤
        C * r ^ Module.finrank ℝ E := by
  obtain ⟨q, hq, hRic⟩ := exists_uniform_bishop_parameter g
  let n := Module.finrank ℝ E
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  let C := (n : ℝ) * euclideanUnitBallVolume n *
    Real.exp (q * ((n - 1 : ℕ) : ℝ) * R)
  have hC : 0 < C := mul_pos
    (mul_pos hnR (euclideanUnitBallVolume_pos n)) (Real.exp_pos _)
  refine ⟨C, hC, fun x r hr hrR => ?_⟩
  have hexp : Real.exp (q * ((n - 1 : ℕ) : ℝ) * r) ≤
      Real.exp (q * ((n - 1 : ℕ) : ℝ) * R) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrR
      (mul_nonneg hq (Nat.cast_nonneg _)))
  have hmodel : modelVolume (-(q ^ 2)) n r ≤ C * r ^ n := by
    calc
      _ ≤ (n : ℝ) * euclideanUnitBallVolume n * r ^ n *
          Real.exp (q * ((n - 1 : ℕ) : ℝ) * r) :=
        modelVolume_neg_sq_le n hn hq hr.le
      _ ≤ (n : ℝ) * euclideanUnitBallVolume n * r ^ n *
          Real.exp (q * ((n - 1 : ℕ) : ℝ) * R) :=
        mul_le_mul_of_nonneg_left hexp
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
            (euclideanUnitBallVolume_pos n).le) (pow_nonneg hr.le n))
      _ = C * r ^ n := by dsimp only [C]; ring
  have hvol := (ball_volume_le_model g x hq hr hRic).trans
    (ENNReal.ofReal_le_ofReal hmodel)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  simpa only [Measure.real, ENNReal.toReal_ofReal
    (mul_nonneg hC.le (pow_nonneg hr.le n))] using hreal

omit [NeZero (Module.finrank ℝ E)] in
private theorem exists_uniform_ball_volume_lower (g : SmoothRiemannianMetric I M)
    {R : ℝ} (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : M) (r : ℝ), 0 < r → r ≤ R →
      c * r ^ Module.finrank ℝ E ≤
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g x r) := by
  let n := Module.finrank ℝ E
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  obtain ⟨ρ, c₀, hρ, hc₀, hsmall⟩ := exists_uniform_small_ball_volume_lower_bound g
  let r₀ := min ρ R
  have hr₀ : 0 < r₀ := lt_min hρ hR
  have hr₀R : r₀ ≤ R := min_le_right _ _
  have hr₀ρ : r₀ ≤ ρ := min_le_left _ _
  let c := c₀ * (r₀ / R) ^ n
  have hc : 0 < c := mul_pos hc₀ (pow_pos (div_pos hr₀ hR) n)
  have hcc : c ≤ c₀ := mul_le_of_le_one_right hc₀.le
    (pow_le_one₀ (div_nonneg hr₀.le hR.le) ((div_le_one hR).mpr hr₀R))
  have hcR : c * R ^ n = c₀ * r₀ ^ n := by
    dsimp only [c]
    rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')]
  have hsmallReal (x : M) (r : ℝ) (hr : 0 < r) (hrρ : r ≤ ρ) :
      c₀ * r ^ n ≤ μ.real (riemannianBallOf g x r) := by
    have h := ENNReal.toReal_mono (measure_ne_top μ _) (hsmall x r hr hrρ)
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hc₀.le,
      ENNReal.toReal_ofReal hr.le] at h
    exact h
  refine ⟨c, hc, fun x r hr hrR => ?_⟩
  rcases le_total r r₀ with hrr₀ | hr₀r
  · exact (mul_le_mul_of_nonneg_right hcc (pow_nonneg hr.le n)).trans
      (hsmallReal x r hr (hrr₀.trans hr₀ρ))
  · calc
      c * r ^ n ≤ c * R ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrR n) hc.le
      _ = c₀ * r₀ ^ n := hcR
      _ ≤ μ.real (riemannianBallOf g x r₀) := hsmallReal x r₀ hr₀ hr₀ρ
      _ ≤ μ.real (riemannianBallOf g x r) :=
        ENNReal.toReal_mono (measure_ne_top μ _)
          (measure_mono (riemannianBallOf_mono g x hr₀r))

/-- On any fixed finite positive radius horizon, the actual metric supplies
positive Euclidean-power volume bounds uniformly in both center and radius.
This includes physical dimension one and requires no connectedness. -/
theorem exists_uniform_ball_volume_bounds (g : SmoothRiemannianMetric I M)
    {R : ℝ} (hR : 0 < R) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (x : M) (r : ℝ), 0 < r → r ≤ R →
        c * r ^ Module.finrank ℝ E ≤
            (riemannianVolumeMeasure I M g).real (riemannianBallOf g x r) ∧
          (riemannianVolumeMeasure I M g).real (riemannianBallOf g x r) ≤
            C * r ^ Module.finrank ℝ E := by
  obtain ⟨c, hc, hlow⟩ := exists_uniform_ball_volume_lower g hR
  obtain ⟨C, hC, hupp⟩ := exists_uniform_ball_volume_upper g R
  exact ⟨c, C, hc, hC, fun x r hr hrR => ⟨hlow x r hr hrR, hupp x r hr hrR⟩⟩

/-- Compact geometry supplies one actual ball-volume doubling coefficient
for all centers and every positive radius whose double lies in the horizon. -/
theorem exists_uniform_ball_volume_doubling (g : SmoothRiemannianMetric I M)
    {R : ℝ} (hR : 0 < R) :
    ∃ D : ℝ, 0 < D ∧ ∀ (x : M) (r : ℝ), 0 < r → 2 * r ≤ R →
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g x (2 * r)) ≤
        D * (riemannianVolumeMeasure I M g).real (riemannianBallOf g x r) := by
  obtain ⟨c, C, hc, hC, hbound⟩ := exists_uniform_ball_volume_bounds g hR
  let n := Module.finrank ℝ E
  let D := (C / c) * (2 : ℝ) ^ n
  have hD : 0 < D := mul_pos (div_pos hC hc) (pow_pos (by norm_num) n)
  have hDc : D * c = C * (2 : ℝ) ^ n := by
    calc
      _ = (C / c * c) * (2 : ℝ) ^ n := by dsimp only [D]; ring
      _ = C * (2 : ℝ) ^ n := by rw [div_mul_cancel₀ _ hc.ne']
  refine ⟨D, hD, fun x r hr h2r => ?_⟩
  have hrR : r ≤ R := (by linarith : r ≤ 2 * r).trans h2r
  calc
    _ ≤ C * (2 * r) ^ n := (hbound x (2 * r) (by positivity) h2r).2
    _ = (C * (2 : ℝ) ^ n) * r ^ n := by rw [mul_pow, mul_assoc]
    _ = (D * c) * r ^ n := by rw [hDc]
    _ = D * (c * r ^ n) := mul_assoc _ _ _
    _ ≤ D * (riemannianVolumeMeasure I M g).real (riemannianBallOf g x r) :=
      mul_le_mul_of_nonneg_left (hbound x r hr hrR).1 hD.le

end RicciFlow.Geometry.Comparison
