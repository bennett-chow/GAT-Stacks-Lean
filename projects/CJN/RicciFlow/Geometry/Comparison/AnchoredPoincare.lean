/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.ZeroRegionPoincare
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalPoincareL2
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability

/-! An actual positive zero region anchors a local geometric Poincare inequality. -/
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

/-- The explicit coefficient for a positive zero region in a Ricci-controlled ball. -/
def anchoredPoincareFactor (g : SmoothRiemannianMetric I M) (o : M)
    (q r : ℝ) (A : Set M) : ℝ :=
  let μ := riemannianVolumeMeasure I M g
  let CP := 8 * r ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
    Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))) *
    (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (3 * r) /
      hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r)
  2 * (1 + μ.real (riemannianBallOf g o r) / μ.real A) *
    (μ.real (riemannianBallOf g o r) * CP / μ.real (riemannianBallOf g o (3 * r)))

/-- A genuine zero region of positive volume supplies the Dirichlet test
bound, at arbitrary scale and without any regularity assumption on the boundary. -/
theorem anchored_test_energy_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (3 * r))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (A : Set M) (hAm : MeasurableSet A) (hAB : A ⊆ riemannianBallOf g o r)
    (hA0 : 0 < (riemannianVolumeMeasure I M g).real A)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hfB : Function.support f ⊆ riemannianBallOf g o r) (hfA : EqOn f (fun _ => 0) A) :
    (∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) ≤
      anchoredPoincareFactor g o q r A *
        ∫ x, g.inner x (gradFun g f x) (gradFun g f x)
          ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let B := riemannianBallOf g o r
  let W := riemannianBallOf g o (3 * r)
  let ν := μ.restrict B
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hopen (r : ℝ) : IsOpen (riemannianBallOf g o r) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hvol (r : ℝ) (hr : 0 < r) : 0 < μ.real (riemannianBallOf g o r) :=
    ENNReal.toReal_pos (riemannianBall_volume_ne_zero_ne_top g hg o hr).1
      (riemannianBall_volume_ne_zero_ne_top g hg o hr).2
  have hB0 : 0 < μ.real B := hvol r hr
  have hW0 : 0 < μ.real W := hvol (3 * r) (by positivity)
  let : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr
      (riemannianBall_volume_ne_zero_ne_top g hg o hr).2⟩
  have hνA : ν.real A = μ.real A := by
    unfold Measure.real ν
    rw [Measure.restrict_apply hAm, inter_eq_left.mpr hAB]
  have hνB : ν.real univ = μ.real B := by
    unfold Measure.real ν
    rw [Measure.restrict_apply_univ]
  let κ := 2 * (1 + μ.real B / μ.real A)
  let CP := 8 * r ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
    Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))) *
    (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (3 * r) /
      hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r)
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hCP : 0 ≤ CP := by
    have hn6 := hyperbolicRadialVolume_pos (d := Module.finrank ℝ E - 1)
      hq (by positivity : 0 < 3 * r)
    have hn2 := hyperbolicRadialVolume_pos (d := Module.finrank ℝ E - 1)
      hq hr
    dsimp [CP]
    positivity
  let C := κ * (μ.real B * CP / μ.real W)
  change _ ≤ C * _
  have hfmem : MemLp f 2 ν :=
    (hf.continuous.memLp_of_hasCompactSupport hfc).mono_measure Measure.restrict_le_self
  let m := ∫ y, f y ∂μ[|B]
  have hanchor := integral_sq_le_of_zero_on_positive_region hfmem
    hAm (by rw [hνA]; exact hA0) hfA m
  rw [hνA, hνB] at hanchor
  have hp := integral_cond_sub_ball_average_sq_le_gradient_sq g hg hn o
    (q := q) (r := r) (ρ := 4 * r) hq hr (by linarith) hRic
    (hf.of_le (by simp)).contMDiffOn
  change (∫ x, (f x - m) ^ 2 ∂μ[|B]) ≤ CP *
    ∫ x, g.inner x (gradFun g f x) (gradFun g f x) ∂μ[|W] at hp
  simp only [ProbabilityTheory.cond,
    integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at hp
  change (μ.real B)⁻¹ * (∫ x, (f x - m) ^ 2 ∂ν) ≤
    CP * ((μ.real W)⁻¹ * ∫ x in W, g.inner x (gradFun g f x) (gradFun g f x) ∂μ) at hp
  have hp' : (∫ x, (f x - m) ^ 2 ∂ν) ≤ (μ.real B * CP / μ.real W) *
      ∫ x in W, g.inner x (gradFun g f x) (gradFun g f x) ∂μ := by
    have h := mul_le_mul_of_nonneg_left hp hB0.le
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
