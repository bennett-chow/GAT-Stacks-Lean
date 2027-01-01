/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Sobolev.CompactLipschitzH1Difference
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz
import CheegerColdingNaber.Analysis.Sobolev.CompactLipschitzH10
import CheegerColdingNaber.Analysis.Sobolev.CompactLipschitzStrongH1
import CheegerColdingNaber.Analysis.Sobolev.LipschitzWeakGradient
import CheegerColdingNaber.Analysis.Sobolev.WeakGradientUniqueness
import CheegerColdingNaber.Analysis.Sobolev.CompactLipschitzH1
import CheegerColdingNaber.Analysis.Sobolev.TensorH1WeakEnergy

/-! Strong smooth approximation preserving a prescribed open support domain. -/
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

/-- Compact intrinsic Lipschitz functions admit canonical H1 approximants
supported in a prescribed open neighborhood of their support, with scalar L2
and actual gradient-energy and gradient-difference convergence. No boundary
regularity is assumed. -/
theorem exists_supported_smooth_h1_approx_of_compact_lipschitz
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hc : HasCompactSupport f) {U : Set M} (hU : IsOpen U) (hsupp : tsupport f ⊆ U) :
    ∃ (v : scalarH10 g U) (S : ℕ → SmoothCcTensorH1 g 0 0),
      (tensorH1ScalarLpNoncompact g (v : TensorH1Compl g 0 0) : M → ℝ)
        =ᵐ[riemannianVolumeMeasure I M g] f ∧
      (∀ n, tsupport (TensorRSField.scalar0 (S n).toCcTensor.toSection) ⊆ U) ∧
      Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop
        (𝓝 (v : TensorH1Compl g 0 0)) ∧
      Tendsto (fun n => eLpNorm (fun x =>
        TensorRSField.scalar0 (S n).toCcTensor.toSection x - f x) 2
        (riemannianVolumeMeasure I M g)) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x,
        normGradSqFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x
        ∂riemannianVolumeMeasure I M g) atTop
        (𝓝 (∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g)) ∧
      Tendsto (fun n => ∫ x, g.inner x
        (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x - gradFun g f x)
        (gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection) x - gradFun g f x)
        ∂riemannianVolumeMeasure I M g) atTop (𝓝 0) := by
  classical
  obtain ⟨v, hv⟩ := exists_scalarH10_of_compact_lipschitz g hf hc hU hsupp
  have hcl : (v : TensorH1Compl g 0 0) ∈ closure
      (((smoothScalarTestsOn g U).map (smoothToTensorH1Compl g 0 0).toLinearMap) :
        Set (TensorH1Compl g 0 0)) := v.property
  obtain ⟨V, hV, hVlim⟩ := mem_closure_iff_seq_limit.mp hcl
  have hchoose (n : ℕ) : ∃ S : SmoothCcTensorH1 g 0 0,
      tsupport (TensorRSField.scalar0 S.toCcTensor.toSection) ⊆ U ∧
        smoothToTensorH1Compl g 0 0 S = V n := hV n
  choose S hSs hSV using hchoose
  have hSlim : Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop
      (𝓝 (v : TensorH1Compl g 0 0)) := by
    simpa only [hSV] using hVlim
  refine ⟨v, S, hv, hSs, hSlim, ?_, ?_, ?_⟩
  · have hscalar := (tensorH1ScalarLpNoncompact g).continuous.continuousAt.tendsto.comp hSlim
    have he (n : ℕ) : eLpNorm (fun x =>
        TensorRSField.scalar0 (S n).toCcTensor.toSection x - f x) 2
        (riemannianVolumeMeasure I M g) =
        edist (tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 (S n)))
          (tensorH1ScalarLpNoncompact g (v : TensorH1Compl g 0 0)) := by
      rw [Lp.edist_def, tensorH1ScalarLpNoncompact_smooth]
      apply eLpNorm_congr_ae
      filter_upwards [MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g (S n).toCcTensor 2),
        hv] with x hx hy
      simp only [Pi.sub_apply, hx, hy]
    simpa only [he, Function.comp_apply] using tendsto_iff_edist_tendsto_0.mp hscalar
  · have hd := (((tensorCovGradL2Compl g 0 0).continuous.tendsto
      (v : TensorH1Compl g 0 0)).comp hSlim).norm.pow 2
    rw [tensorH1_compact_lipschitz_self_energy g hf hc _ hv] at hd
    apply hd.congr'
    apply Eventually.of_forall
    intro n
    dsimp only [Function.comp_apply]
    rw [tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe,
      UniformSpace.Completion.norm_coe, scalar_covGrad_norm_sq_energy_noncompact]
    rfl
  · have hzero := hSlim.sub_const (v : TensorH1Compl g 0 0)
    simp only [sub_self] at hzero
    have hd := (((tensorCovGradL2Compl g 0 0).continuous.tendsto 0).comp hzero).norm.pow 2
    simp only [map_zero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hd
    apply hd.congr'
    apply Eventually.of_forall
    intro n
    obtain ⟨C, _, hC⟩ := Geometry.exists_riemannian_lipschitz_of_contMDiff_of_hasCompactSupport
      g ((TensorRSField.scalar0_smooth (S n).toCcTensor.toSection).of_le (by simp))
      (SmoothCcTensor.hasCompactSupport_scalar0 g (S n).toCcTensor)
    have hrep : (tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 (S n)) : M → ℝ)
        =ᵐ[riemannianVolumeMeasure I M g] TensorRSField.scalar0 (S n).toCcTensor.toSection := by
      rw [tensorH1ScalarLpNoncompact_smooth]
      exact MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g (S n).toCcTensor 2)
    exact tensorH1_compact_lipschitz_sub_energy g hC hf
      (SmoothCcTensor.hasCompactSupport_scalar0 g (S n).toCcTensor) hc _ _ hrep hv
end DifferentialGeometry
