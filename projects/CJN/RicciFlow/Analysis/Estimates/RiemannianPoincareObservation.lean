/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalPoincareL2
import RicciFlow.Analysis.Estimates.RiemannianVolumeObservation
import RicciFlow.Analysis.Estimates.RiemannianSmoothTestRecovery
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Operator.GradientEnergySupport

/-! The local Riemannian Poincare inequality in one common volume normalization.
Inner sublevels of the actual weighted ball probabilities retain the exact
unit-ball denominator. Their variances use the actual smaller-ball means and
are bounded by gradient energy on the threefold buffer. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal ProbabilityTheory
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
open Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The local L2 Poincare inequality in an arbitrary common nonnegative volume
normalization. It has the same reference factor on both balls. -/
theorem normalized_integral_sub_ball_average_sq_le_gradient_sq
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (3 * r))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f)
    {c : ℝ} (hc0 : 0 ≤ c) :
    c * (∫ x in riemannianBallOf g o r,
      (f x - ∫ y, f y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]) ^ 2
        ∂riemannianVolumeMeasure I M g) ≤
      (8 * r ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r)))) *
      (c * ∫ y in riemannianBallOf g o (3 * r), normGradSqFun g f y
        ∂riemannianVolumeMeasure I M g) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let m := ∫ y, f y ∂μ[|riemannianBallOf g o r]
  have hi : IntegrableOn (fun x => (f x - m) ^ 2) (riemannianBallOf g o r) μ :=
    ((((hf.continuous.sub continuous_const).pow 2).continuousOn.integrableOn_compact
      (hg.closedEBall_isCompact o r))).mono_set (by
        intro x hx
        exact (show riemannianEDistOf g o x < ENNReal.ofReal r from hx).le)
  have hgrad : Integrable (normGradSqFun g f) μ :=
    (normGradSqFun_contMDiff g hf).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_normGradSqFun g hc)
  have hp := lintegral_enorm_sub_ball_average_sq_le_gradient_sq g hg hn o hq hr hRic
    (hf.of_le (by simp)).contMDiffOn
  have heq (x : M) : ‖f x - m‖ₑ ^ 2 = ENNReal.ofReal ((f x - m) ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  change (∫⁻ x in riemannianBallOf g o r, ‖f x - m‖ₑ ^ 2 ∂μ) ≤
    ENNReal.ofReal (8 * r ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
      Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r)))) *
    ∫⁻ y in riemannianBallOf g o (3 * r), ENNReal.ofReal (normGradSqFun g f y) ∂μ at hp
  simp_rw [heq] at hp
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hgrad.restrict
      (Eventually.of_forall (normGradSqFun_nonneg g f)),
    ← ENNReal.ofReal_mul (by positivity)] at hp
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (integral_nonneg fun x => normGradSqFun_nonneg g f x))).mp hp
  have hh := mul_le_mul_of_nonneg_left hreal hc0
  simpa only [mul_left_comm c] using hh


variable [NeZero (Module.finrank ℝ E)]

omit [ConnectedSpace M] in
/-- An inner sublevel of the actual weighted ball probability has exactly the
same unit-volume density as the corresponding Riemannian inner ball. -/
theorem setIntegral_unit_weighted_riemannianBallProbability
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {r ρ : ℝ} (hρ : 0 < ρ) (hrρ : r ≤ ρ) (f : M → ℝ) :
    let V := riemannianVolumeMeasure I M g
    let σ : FiniteMeasure (riemannianClosedBallOf g o ρ) :=
      (V (riemannianBallOf g o ρ) / V (riemannianBallOf g o 1)).toNNReal •
        (riemannianBallProbability g hg o ρ hρ).toFiniteMeasure
    (∫ x in {x : riemannianClosedBallOf g o ρ | (x : M) ∈ riemannianBallOf g o r},
      f x ∂(σ : Measure _)) =
      (V (riemannianBallOf g o 1)).toReal⁻¹ * ∫ x in riemannianBallOf g o r, f x ∂V := by
  let V := riemannianVolumeMeasure I M g
  let σ : FiniteMeasure (riemannianClosedBallOf g o ρ) :=
    (V (riemannianBallOf g o ρ) / V (riemannianBallOf g o 1)).toNNReal •
      (riemannianBallProbability g hg o ρ hρ).toFiniteMeasure
  have hD : MeasurableSet (riemannianClosedBallOf g o ρ) :=
    (isClosed_le (continuous_riemannianEDist g o) continuous_const).measurableSet
  have hh := (MeasurableEmbedding.subtype_coe hD).setIntegral_map
    (μ := (σ : Measure _)) f (riemannianBallOf g o r)
  rw [map_unit_weighted_riemannianBallProbability_eq_smul_restrict g hg o hρ,
    Measure.restrict_smul, integral_smul_nnreal_measure,
    Measure.restrict_restrict_of_subset (riemannianBallOf_mono g o hrρ)] at hh
  simp only [NNReal.smul_def, smul_eq_mul, NNReal.coe_inv,
    ENNReal.coe_toNNReal_eq_toReal] at hh
  exact hh.symm

/-- The actual smaller-ball variance in a unit-normalized observation is
controlled by the observed gradient energy on its threefold buffer. -/
theorem unit_weighted_ball_variance_le_gradient_energy
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (3 * r))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f) :
    let V := riemannianVolumeMeasure I M g
    let σ : FiniteMeasure (riemannianClosedBallOf g o (3 * r)) :=
      (V (riemannianBallOf g o (3 * r)) / V (riemannianBallOf g o 1)).toNNReal •
        (riemannianBallProbability g hg o (3 * r) (by positivity)).toFiniteMeasure
    let S := {x : riemannianClosedBallOf g o (3 * r) | (x : M) ∈ riemannianBallOf g o r}
    (∫ x in S, (f x - (∫ y in S, f y ∂(σ : Measure _)) / (σ S : ℝ)) ^ 2
      ∂(σ : Measure _)) ≤
      (8 * r ^ 2 * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r)))) *
      ∫ x : riemannianClosedBallOf g o (3 * r), normGradSqFun g f x ∂(σ : Measure _) := by
  let V := riemannianVolumeMeasure I M g
  let σ : FiniteMeasure (riemannianClosedBallOf g o (3 * r)) :=
    (V (riemannianBallOf g o (3 * r)) / V (riemannianBallOf g o 1)).toNNReal •
      (riemannianBallProbability g hg o (3 * r) (by positivity)).toFiniteMeasure
  let S := {x : riemannianClosedBallOf g o (3 * r) | (x : M) ∈ riemannianBallOf g o r}
  let a := (V (riemannianBallOf g o 1)).toReal⁻¹
  have hInt (h : M → ℝ) : (∫ x in S, h x ∂(σ : Measure _)) =
      a * ∫ x in riemannianBallOf g o r, h x ∂V :=
    setIntegral_unit_weighted_riemannianBallProbability g hg o (by positivity)
      (by linarith : r ≤ 3 * r) h
  have hmass : (σ S : ℝ) = a * (V (riemannianBallOf g o r)).toReal := by
    have hh := hInt (fun _ => 1)
    simpa only [integral_const, Measure.restrict_apply_univ, smul_eq_mul, mul_one,
      Measure.real, ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ENNReal.coe_toReal] using hh
  have ha : a ≠ 0 := inv_ne_zero (ENNReal.toReal_ne_zero.mpr
    (riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : (0 : ℝ) < 1)))
  have hm : (∫ y in S, f y ∂(σ : Measure _)) / (σ S : ℝ) =
      ∫ y, f y ∂V[|riemannianBallOf g o r] := by
    rw [hInt, hmass, ProbabilityTheory.cond, integral_smul_measure,
      ENNReal.toReal_inv, smul_eq_mul]
    field_simp
  change (∫ x in S, (f x - (∫ y in S, f y ∂(σ : Measure _)) / (σ S : ℝ)) ^ 2
      ∂(σ : Measure _)) ≤ _
  rw [hm, hInt (fun x => (f x - ∫ y, f y ∂V[|riemannianBallOf g o r]) ^ 2)]
  rw [integral_unit_weighted_riemannianBallProbability g hg o
    (show 0 < 3 * r by positivity) (normGradSqFun g f)]
  exact normalized_integral_sub_ball_average_sq_le_gradient_sq g hg hn o hq hr hRic hf hc
    (inv_nonneg.mpr ENNReal.toReal_nonneg)

end RicciFlow.Analysis.Estimates
