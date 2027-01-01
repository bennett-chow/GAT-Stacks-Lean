/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.SupportedRiemannianSmoothRecovery
import RicciFlow.Analysis.Sobolev.RiemannianEnergyDomain

/-!
# Compact smooth recovery of supported finite Cheeger-energy classes

On a proper Riemannian member, every finite-energy L2 class vanishing off a
closed ball admits compact smooth recovery in any larger open ball. The actual
scalar L2 convergence and raw metric energy convergence are both retained.
The construction lifts to canonical H1, uses the proved buffered Dirichlet
membership, and applies the exact smooth gradient-energy identity. It needs no
finite total volume, positive dimension, or boundary regularity of the balls.
-/

noncomputable section
open Set Filter Metric MeasureTheory Bundle Manifold
open scoped Topology ENNReal NNReal Manifold ContDiff BoundedContinuousFunction
namespace RicciFlow.Analysis.Sobolev
open DifferentialGeometry Geometry.Riemannian Geometry.Operator Integral.Measure
open Analysis.Parabolic.TensorSpectral Integral.L2 Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ProperSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem lipschitzPreEnergy_smooth_scalar_eq
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (S : SmoothCcTensorH1 g 0 0) :
    lipschitzPreEnergy (riemannianVolumeMeasure I M g)
      (TensorRSField.scalar0 S.toCcTensor.toSection) =
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal
        (‖tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 S)‖ ^ 2) := by
  have hfs := TensorRSField.scalar0_smooth S.toCcTensor.toSection
  have hfc := SmoothCcTensor.hasCompactSupport_scalar0 g S.toCcTensor
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hi : Integrable (normGradSqFun g (TensorRSField.scalar0 S.toCcTensor.toSection)) μ :=
    (normGradSqFun_contMDiff g hfs).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_normGradSqFun g hfc)
  rw [lipschitzPreEnergy_eq_half_gradientEnergy g hmetric hfs,
    ← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall (normGradSqFun_nonneg g _)),
    tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe,
    UniformSpace.Completion.norm_coe, scalar_covGrad_norm_sq_energy_noncompact]
  rfl

/-- Every finite-energy scalar class supported in a closed ball has compact
smooth recovery in any larger open ball, with its exact raw metric energy. -/
theorem exists_supported_smooth_cheeger_recovery
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (o : M) (u : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hu : cheegerEnergy (riemannianVolumeMeasure I M g) u ≠ (∞ : ℝ≥0∞))
    {a b : ℝ} (hab : a < b)
    (hsupp : ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∉ closedBall o a → u x = 0) :
    ∃ (f : ℕ → M → ℝ) (_ : ∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f n))
      (_ : ∀ n, HasCompactSupport (f n)) (_ : ∀ n, tsupport (f n) ⊆ ball o b)
      (hf : ∀ n, MemLp (f n) 2 (riemannianVolumeMeasure I M g)),
      Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 u) ∧
      Tendsto (fun n => lipschitzPreEnergy (riemannianVolumeMeasure I M g) (f n))
        atTop (𝓝 (cheegerEnergy (riemannianVolumeMeasure I M g) u)) := by
  obtain ⟨U, hU⟩ := (cheegerEnergy_lt_top_iff_mem_range_tensorH1ScalarLp g hmetric u).mp
    (lt_top_iff_ne_top.mpr hu)
  obtain ⟨S, hs, hSlim⟩ := exists_supported_smooth_riemannian_h1_recovery
    g hmetric o U hab (by simpa only [hU] using hsupp)
  let f (n : ℕ) := TensorRSField.scalar0 (S n).toCcTensor.toSection
  have hf (n : ℕ) : MemLp (f n) 2 (riemannianVolumeMeasure I M g) :=
    SmoothCcTensor.memLp_scalar0 g (S n).toCcTensor 2
  refine ⟨f, fun n => TensorRSField.scalar0_smooth (S n).toCcTensor.toSection,
    fun n => SmoothCcTensor.hasCompactSupport_scalar0 g (S n).toCcTensor, hs, hf, ?_, ?_⟩
  · have hh := (tensorH1ScalarLpNoncompact g).continuous.continuousAt.tendsto.comp hSlim
    simpa only [Function.comp_def, tensorH1ScalarLpNoncompact_smooth, hU] using hh
  · have hn := ((tensorCovGradL2Compl g 0 0).continuous.continuousAt.tendsto.comp
      hSlim).norm.pow 2
    have hh := ENNReal.Tendsto.const_mul (ENNReal.continuous_ofReal.tendsto _ |>.comp hn)
      (Or.inr (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ (∞ : ℝ≥0∞)))
    rw [← cheegerEnergy_tensorH1ScalarLp_eq g hmetric, hU] at hh
    simpa only [Function.comp_def, f, lipschitzPreEnergy_smooth_scalar_eq g hmetric] using hh
end RicciFlow.Analysis.Sobolev
