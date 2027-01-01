/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.RiemannianDistancePoint
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.ZeroRegionPoincare
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalPoincareL2
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability

/-! Compact tests in a ball with an exterior anchor satisfy energy coercivity. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual compact smooth tests supported in a ball satisfy one energy coercivity
bound. An endpoint at distance at least twice the radius supplies a positive-volume
zero region. The endpoint rules out a ball equal to a compact whole manifold. -/
theorem exists_ball_test_energy_coercivity
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o y : M) {R q : ℝ} (hR : 0 < R) (hq : 0 ≤ q)
    (hy : 2 * R ≤ (riemannianEDistOf g o y).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (9 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : M → ℝ}, ContMDiff I 𝓘(ℝ, ℝ) ∞ f →
      HasCompactSupport f → Function.support f ⊆ riemannianBallOf g o R →
      (∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) ≤
        C * ∫ x, g.inner x (gradFun g f x) (gradFun g f x)
          ∂riemannianVolumeMeasure I M g := by
  obtain ⟨p, hp⟩ := exists_riemannian_point_at_distance g hg o y (by positivity) hy
  let μ := riemannianVolumeMeasure I M g
  let A := riemannianBallOf g p (R / 2)
  let B := riemannianBallOf g o (3 * R)
  let W := riemannianBallOf g o (9 * R)
  let ν := μ.restrict B
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hopen (z : M) (r : ℝ) : IsOpen (riemannianBallOf g z r) :=
    isOpen_lt (continuous_riemannianEDist g z) continuous_const
  have hvol (z : M) (r : ℝ) (hr : 0 < r) : 0 < μ.real (riemannianBallOf g z r) :=
    ENNReal.toReal_pos (riemannianBall_volume_ne_zero_ne_top g hg z hr).1
      (riemannianBall_volume_ne_zero_ne_top g hg z hr).2
  have hA0 : 0 < μ.real A := hvol p (R / 2) (by positivity)
  have hB0 : 0 < μ.real B := hvol o (3 * R) (by positivity)
  have hW0 : 0 < μ.real W := hvol o (9 * R) (by positivity)
  let : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr
      (riemannianBall_volume_ne_zero_ne_top g hg o (by positivity : 0 < 3 * R)).2⟩
  have hAB : A ⊆ B := by
    intro x hx
    change riemannianEDistOf g o x < ENNReal.ofReal (3 * R)
    change riemannianEDistOf g p x < ENNReal.ofReal (R / 2) at hx
    calc
      _ ≤ riemannianEDistOf g o p + riemannianEDistOf g p x :=
        riemannianEDistOf_triangle g o p x
      _ ≤ ENNReal.ofReal (2 * R) + ENNReal.ofReal (R / 2) := by
        rw [hp]
        exact add_le_add le_rfl hx.le
      _ = ENNReal.ofReal (2 * R + R / 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have hdisj : Disjoint A (riemannianBallOf g o R) := by
    apply disjoint_left.mpr
    intro x hxA hxR
    change riemannianEDistOf g p x < ENNReal.ofReal (R / 2) at hxA
    change riemannianEDistOf g o x < ENNReal.ofReal R at hxR
    have hh : ENNReal.ofReal (2 * R) < ENNReal.ofReal (2 * R) := by
      calc
        _ = riemannianEDistOf g o p := hp.symm
        _ ≤ riemannianEDistOf g o x + riemannianEDistOf g x p :=
          riemannianEDistOf_triangle g o x p
        _ < ENNReal.ofReal R + ENNReal.ofReal (R / 2) :=
          ENNReal.add_lt_add hxR (by rwa [riemannianEDistOf_comm])
        _ = ENNReal.ofReal (R + R / 2) := by
          rw [ENNReal.ofReal_add hR.le (by positivity)]
        _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    exact lt_irrefl _ hh
  have hνA : ν.real A = μ.real A := by
    unfold Measure.real ν
    rw [Measure.restrict_apply (hopen p (R / 2)).measurableSet, inter_eq_left.mpr hAB]
  have hνB : ν.real univ = μ.real B := by
    unfold Measure.real ν
    rw [Measure.restrict_apply_univ]
  let κ := 2 * (1 + μ.real B / μ.real A)
  let CP := (8 * (3 * R) ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
    Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (6 * R)))) *
      (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (9 * R) /
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (3 * R))
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hCP : 0 ≤ CP := by
    have hn9 := hyperbolicRadialVolume_pos (d := Module.finrank ℝ E - 1)
      hq (by positivity : 0 < 9 * R)
    have hn3 := hyperbolicRadialVolume_pos (d := Module.finrank ℝ E - 1)
      hq (by positivity : 0 < 3 * R)
    dsimp [CP]
    positivity
  let C := κ * (μ.real B * CP / μ.real W)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro f hf hfc hfR
  have hfB : Function.support f ⊆ B :=
    hfR.trans (riemannianBallOf_mono g o (by linarith))
  have hfA : EqOn f (fun _ => 0) A := by
    intro x hx
    by_contra hne
    exact disjoint_left.mp hdisj hx (hfR hne)
  have hfmem : MemLp f 2 ν :=
    (hf.continuous.memLp_of_hasCompactSupport hfc).mono_measure Measure.restrict_le_self
  let m := ∫ y, f y ∂μ[|B]
  have hanchor := integral_sq_le_of_zero_on_positive_region hfmem
    (hopen p (R / 2)).measurableSet (by rw [hνA]; exact hA0) hfA m
  rw [hνA, hνB] at hanchor
  have hpoin := integral_cond_sub_ball_average_sq_le_gradient_sq g hg hn o
    (q := q) (r := 3 * R) (ρ := 10 * R) hq (by positivity) (by linarith)
    (by convert hRic using 1; congr 1; ring) (hf.of_le (by simp)).contMDiffOn
  have hthree : (3 : ℝ) * (3 * R) = 9 * R := by ring
  have htwo : (2 : ℝ) * (3 * R) = 6 * R := by ring
  simp only [hthree, htwo] at hpoin
  change (∫ x, (f x - m) ^ 2 ∂μ[|B]) ≤ CP *
    ∫ x, g.inner x (gradFun g f x) (gradFun g f x) ∂μ[|W] at hpoin
  simp only [ProbabilityTheory.cond,
    integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at hpoin
  change (μ.real B)⁻¹ * (∫ x, (f x - m) ^ 2 ∂ν) ≤
    CP * ((μ.real W)⁻¹ * ∫ x in W, g.inner x (gradFun g f x) (gradFun g f x) ∂μ) at hpoin
  have hp' : (∫ x, (f x - m) ^ 2 ∂ν) ≤ (μ.real B * CP / μ.real W) *
      ∫ x in W, g.inner x (gradFun g f x) (gradFun g f x) ∂μ := by
    have h := mul_le_mul_of_nonneg_left hpoin hB0.le
    calc
      _ = μ.real B * ((μ.real B)⁻¹ * ∫ x, (f x - m) ^ 2 ∂ν) := by
        rw [← mul_assoc, mul_inv_cancel₀ hB0.ne', one_mul]
      _ ≤ _ := by convert h using 1; ring
  have hgradcs := hasCompactSupport_grad_g g ⟨f, hf⟩ hfc
  have henergycs : HasCompactSupport
      (fun x => g.inner x (gradFun g f x) (gradFun g f x)) := by
    apply hgradcs.mono'
    intro x hx
    by_contra hnz
    have hz : gradFun g f x = 0 := by
      by_contra hne
      exact hnz (subset_tsupport _ hne)
    exact hx (by dsimp only; rw [hz, map_zero])
  have henergy : Integrable (fun x => g.inner x (gradFun g f x) (gradFun g f x)) μ :=
    (TangentBundle.continuous_g_inner_of_smooth_sections g (gradG g ⟨f, hf⟩)
      (gradG g ⟨f, hf⟩)).integrable_of_hasCompactSupport henergycs
  have hwhole : (∫ x, f x ^ 2 ∂ν) = ∫ x, f x ^ 2 ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hf0 : f x = 0 := by by_contra hnz; exact hx (hfB hnz)
    rw [hf0, zero_pow (by norm_num : 2 ≠ 0)]
  rw [hwhole] at hanchor
  exact hanchor.trans ((mul_le_mul_of_nonneg_left hp' hκ).trans (by
    change κ * ((μ.real B * CP / μ.real W) * _) ≤ C * _
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left
      (setIntegral_le_integral henergy
        (Eventually.of_forall fun x => metric_inner_self_nonneg g x (gradFun g f x)))
    positivity))
end DifferentialGeometry
