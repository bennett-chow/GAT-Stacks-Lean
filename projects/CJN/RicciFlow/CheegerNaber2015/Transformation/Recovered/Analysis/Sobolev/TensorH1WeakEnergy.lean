/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.TensorH1WeakGradient
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactTensorH1Norm

/-! Canonical H1 derivative energy equals actual weak-gradient energy. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] in
private theorem abs_sqrt_inner_sub_le (g : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    |Real.sqrt (g.inner x v v) - Real.sqrt (g.inner x w w)| ≤
      Real.sqrt (g.inner x (v - w) (v - w)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hnorm (z : TangentSpace I x) : ‖z‖ = Real.sqrt (g.inner x z z) :=
    norm_eq_sqrt_real_inner z
  rw [← hnorm, ← hnorm, ← hnorm]
  exact abs_norm_sub_norm_le v w

/-- Every canonical scalar H1 element has an actual weak gradient whose
geometric integral energy is exactly the squared norm of its canonical tensor
derivative. No global compactness or supplied gradient representative is used. -/
theorem tensorH1_exists_weak_gradient_energy_noncompact
    (g : SmoothRiemannianMetric I M) (u : TensorH1Compl g 0 0) :
    ∃ G : ∀ x : M, TangentSpace I x,
      HasWeakRiemannianGradLp g (tensorH1ScalarLpNoncompact g u) G ∧
      MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
        (riemannianVolumeMeasure I M g) ∧
      ‖tensorCovGradL2Compl g 0 0 u‖ ^ 2 =
        ∫ x, g.inner x (G x) (G x) ∂riemannianVolumeMeasure I M g := by
  obtain ⟨G, hG, hGn, S, hS, hGlim⟩ := tensorH1_exists_weak_gradient_noncompact g u
  let μ := riemannianVolumeMeasure I M g
  let V (n : ℕ) := gradFun g (TensorRSField.scalar0 (S n).toCcTensor.toSection)
  let N (n : ℕ) (x : M) := Real.sqrt (g.inner x (V n x) (V n x))
  let W (x : M) := Real.sqrt (g.inner x (G x) (G x))
  have hN (n : ℕ) : MemLp (N n) 2 μ := memLp_metric_grad_of_compactSupport g
    (TensorRSField.scalar0_smooth (S n).toCcTensor.toSection)
    (SmoothCcTensor.hasCompactSupport_scalar0 g (S n).toCcTensor) 2
  have hlim : Tendsto (fun n => eLpNorm (fun x => N n x - W x) 2 μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGlim (fun _ => bot_le)
    intro n
    apply eLpNorm_mono_ae ((hN n).aestronglyMeasurable.sub hGn.aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact abs_sqrt_inner_sub_le g x (V n x) (G x)
  have hE := Analysis.Integration.tendsto_integral_sq_of_eLpNorm_two hN hGn hlim
  have hSq (n : ℕ) : (∫ x, N n x ^ 2 ∂μ) =
      ‖tensorCovGradL2Compl g 0 0 (smoothToTensorH1Compl g 0 0 (S n))‖ ^ 2 := by
    rw [tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe,
      UniformSpace.Completion.norm_coe, scalar_covGrad_norm_sq_energy_noncompact]
    apply integral_congr_ae
    filter_upwards with x
    exact Real.sq_sqrt (metric_inner_self_nonneg g x (V n x))
  have hWSq : (∫ x, W x ^ 2 ∂μ) = ∫ x, g.inner x (G x) (G x) ∂μ := by
    apply integral_congr_ae
    filter_upwards with x
    exact Real.sq_sqrt (metric_inner_self_nonneg g x (G x))
  change Tendsto (fun n => ∫ x, N n x ^ 2 ∂μ) atTop (𝓝 (∫ x, W x ^ 2 ∂μ)) at hE
  simp_rw [hSq, hWSq] at hE
  have hD := (((tensorCovGradL2Compl g 0 0).continuous.tendsto u).comp hS).norm.pow 2
  exact ⟨G, hG, hGn, tendsto_nhds_unique hD hE⟩
end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
