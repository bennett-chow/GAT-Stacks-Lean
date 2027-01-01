/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.LipschitzWeakGradient
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.WeakGradientUniqueness
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.CompactLipschitzH1
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.TensorH1WeakEnergy

/-! Actual gradient identification and strong smooth approximation of Lipschitz functions. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure Tensor0SBundle
open Geometry.Operator Geometry.Riemannian Analysis.Sobolev.IntrinsicLp Analysis.Sobolev.Chart
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compact Lipschitz functions have square-integrable actual metric gradients
on noncompact manifolds. -/
theorem memLp_metric_grad_compact_lipschitz
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hc : HasCompactSupport f) :
    MemLp (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) 2
      (riemannianVolumeMeasure I M g) := by
  have hm := normGradSqFun_aestronglyMeasurable_noncompact g (ae_mdiff_of_lip g hf)
  have hs := Real.continuous_sqrt.comp_aestronglyMeasurable hm
  apply (memLp_two_iff_integrable_sq hs).mpr
  simpa only [Function.comp_apply, Real.sq_sqrt (normGradSqFun_nonneg g f _)] using
    integrable_normGradSq_compact_lipschitz g hf hc

private theorem actual_gradient_eq
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hc : HasCompactSupport f) (v : TensorH1Compl g 0 0)
    (hv : (tensorH1ScalarLpNoncompact g v : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] f)
    {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g (tensorH1ScalarLpNoncompact g v) G)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g)) :
    G =ᵐ[riemannianVolumeMeasure I M g] gradFun g f := by
  have hGf : HasWeakRiemannianGradLp g f G := by
    refine ⟨hG.1, fun X hX => ?_⟩
    rw [hG.pairing_eq X hX]
    congr 1
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hx]
  exact hGf.ae_eq_noncompact (weak_grad_of_lip_noncompact g hf)
    ((Lp.memLp (tensorH1ScalarLpNoncompact g v)).ae_eq hv) hGn
    (memLp_metric_grad_compact_lipschitz g hf hc)

/-- Every canonical H1 representative of a compact Lipschitz function has
derivative energy equal to the integral of its actual gradient squared. -/
theorem tensorH1_compact_lipschitz_self_energy
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hc : HasCompactSupport f) (v : TensorH1Compl g 0 0)
    (hv : (tensorH1ScalarLpNoncompact g v : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] f) :
    ‖tensorCovGradL2Compl g 0 0 v‖ ^ 2 =
      ∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g := by
  obtain ⟨G, hG, hGn, hE⟩ := tensorH1_exists_weak_gradient_energy_noncompact g v
  rw [hE]
  apply integral_congr_ae
  filter_upwards [actual_gradient_eq g hf hc v hv hG hGn] with x hx
  rw [hx]
  rfl

/-- Compact Lipschitz functions admit compact smooth approximants converging
in scalar L2 and in the actual metric-gradient L2 on noncompact manifolds. -/
theorem exists_smooth_strongH1_approx_of_compact_lipschitz
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hc : HasCompactSupport f) :
    ∃ F : ℕ → M → ℝ, (∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (F n)) ∧
      (∀ n, HasCompactSupport (F n)) ∧
      Tendsto (fun n => eLpNorm (fun x => F n x - f x) 2
        (riemannianVolumeMeasure I M g)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => Real.sqrt (g.inner x
        (gradFun g (F n) x - gradFun g f x) (gradFun g (F n) x - gradFun g f x))) 2
        (riemannianVolumeMeasure I M g)) atTop (𝓝 0) := by
  obtain ⟨v, hv⟩ := exists_tensorH1_of_compact_lipschitz g hf hc
  obtain ⟨G, hG, hGn, S, hS, hlim⟩ := tensorH1_exists_weak_gradient_noncompact g v
  have heq := actual_gradient_eq g hf hc v hv hG hGn
  let F (n : ℕ) := TensorRSField.scalar0 (S n).toCcTensor.toSection
  refine ⟨F, (fun n => TensorRSField.scalar0_smooth (S n).toCcTensor.toSection),
    (fun n => SmoothCcTensor.hasCompactSupport_scalar0 g (S n).toCcTensor), ?_, ?_⟩
  · have hscalar := (tensorH1ScalarLpNoncompact g).continuous.continuousAt.tendsto.comp hS
    have he (n : ℕ) : eLpNorm (fun x => F n x - f x) 2
        (riemannianVolumeMeasure I M g) =
        edist (tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 (S n)))
          (tensorH1ScalarLpNoncompact g v) := by
      rw [Lp.edist_def, tensorH1ScalarLpNoncompact_smooth]
      apply eLpNorm_congr_ae
      filter_upwards [MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g (S n).toCcTensor 2),
        hv] with x hx hy
      change F n x - f x = _ - _
      rw [hx, hy]
    simpa only [he, Function.comp_apply] using tendsto_iff_edist_tendsto_0.mp hscalar
  · convert hlim using 1
    funext n
    apply eLpNorm_congr_ae
    filter_upwards [heq] with x hx
    rw [hx]
end DifferentialGeometry
