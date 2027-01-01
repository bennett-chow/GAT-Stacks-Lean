/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.ZeroRegionPoincare
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalPoincareL2
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability

/-! Actual annular test functions satisfy global energy coercivity. -/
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

/-- One finite energy-coercivity constant precedes every actual smooth compact
annular test. The inner zero ball supplies the anchor; compactness of the whole
manifold and pointwise regularity of the annular boundary are not assumed. -/
theorem exists_annular_test_energy_coercivity
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 6)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : M → ℝ}, ContMDiff I 𝓘(ℝ, ℝ) ∞ f →
      HasCompactSupport f → Function.support f ⊆ riemannianBallOf g o 2 →
      EqOn f (fun _ => 0) (riemannianBallOf g o 1) →
      (∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) ≤
        C * ∫ x, g.inner x (gradFun g f x) (gradFun g f x)
          ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let A := riemannianBallOf g o 1
  let B := riemannianBallOf g o 2
  let W := riemannianBallOf g o 6
  let ν := μ.restrict B
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hopen (r : ℝ) : IsOpen (riemannianBallOf g o r) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hvol (r : ℝ) (hr : 0 < r) : 0 < μ.real (riemannianBallOf g o r) :=
    ENNReal.toReal_pos (riemannianBall_volume_ne_zero_ne_top g hg o hr).1
      (riemannianBall_volume_ne_zero_ne_top g hg o hr).2
  have hA0 : 0 < μ.real A := hvol 1 (by norm_num)
  have hB0 : 0 < μ.real B := hvol 2 (by norm_num)
  have hW0 : 0 < μ.real W := hvol 6 (by norm_num)
  let : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr
      (riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : (0 : ℝ) < 2)).2⟩
  have hAB : A ⊆ B := riemannianBallOf_mono g o (by norm_num)
  have hνA : ν.real A = μ.real A := by
    unfold Measure.real ν
    rw [Measure.restrict_apply (hopen 1).measurableSet, inter_eq_left.mpr hAB]
  have hνB : ν.real univ = μ.real B := by
    unfold Measure.real ν
    rw [Measure.restrict_apply_univ]
  let κ := 2 * (1 + μ.real B / μ.real A)
  let CP := (8 * (2 : ℝ) ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
    Real.exp (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * 4))) *
      (hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) 6 /
        hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) 2)
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hCP : 0 ≤ CP := by
    have hn6 := hyperbolicRadialVolume_pos (d := Module.finrank ℝ E - 1)
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 6)
    have hn2 := hyperbolicRadialVolume_pos (d := Module.finrank ℝ E - 1)
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 2)
    dsimp [CP]
    positivity
  let C := κ * (μ.real B * CP / μ.real W)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro f hf hfc hfB hfA
  have hfmem : MemLp f 2 ν :=
    (hf.continuous.memLp_of_hasCompactSupport hfc).mono_measure Measure.restrict_le_self
  let m := ∫ y, f y ∂μ[|B]
  have hanchor := integral_sq_le_of_zero_on_positive_region hfmem
    (hopen 1).measurableSet (by rw [hνA]; exact hA0) hfA m
  rw [hνA, hνB] at hanchor
  have hp := integral_cond_sub_ball_average_sq_le_gradient_sq g hg hn o
    (q := 1) (r := 2) (ρ := 7) (by norm_num) (by norm_num) (by norm_num)
    (by convert hRic using 1 <;> norm_num) (hf.of_le (by simp)).contMDiffOn
  simp only [show (3 : ℝ) * 2 = 6 by norm_num,
    show (2 : ℝ) * 2 = 4 by norm_num, one_mul] at hp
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
