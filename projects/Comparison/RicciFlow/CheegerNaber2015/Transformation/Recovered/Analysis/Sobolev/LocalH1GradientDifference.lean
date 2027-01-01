/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.CompactLipschitzStrongH1
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.WeakGradientIdentification
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.WeakGradientLinearity

/-! Identification of the weak harmonic error with the actual gradient difference. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.Measure Geometry.Operator
open Analysis.Sobolev.IntrinsicLp
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On an open smooth locus, the actual finite-energy weak gradient of a canonical
H1 difference equals the classical gradient difference almost everywhere. The
second representative is compact Lipschitz and agrees locally with the datum. -/
theorem tensorH1_weak_error_gradient_eq_actual_difference
    (g : SmoothRiemannianMetric I M) {U : Set M} (hU : IsOpen U)
    {F f b : M → ℝ} {Lf : ℝ≥0}
    (hF : ∀ x y, edist (F x) (F y) ≤ (Lf : ℝ≥0∞) * riemannianEDistOf g x y)
    (hFc : HasCompactSupport F) (hFf : ∀ x ∈ U, F =ᶠ[𝓝 x] f)
    (hb : ContMDiffOn I 𝓘(ℝ, ℝ) 1 b U)
    (u₀ u : TensorH1Compl g 0 0)
    (hrep₀ : (tensorH1ScalarLpNoncompact g u₀ : M → ℝ)
      =ᵐ[riemannianVolumeMeasure I M g] F)
    (hrep : (tensorH1ScalarLpNoncompact g u : M → ℝ)
      =ᵐ[riemannianVolumeMeasure I M g] b)
    {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g (tensorH1ScalarLpNoncompact g (u - u₀)) G)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g)) :
    G =ᵐ[(riemannianVolumeMeasure I M g).restrict U]
      (fun x => gradFun g b x - gradFun g f x) := by
  let μ := riemannianVolumeMeasure I M g
  let J := tensorH1ScalarLpNoncompact g
  obtain ⟨Gu, hGu, hGun, _⟩ := tensorH1_exists_weak_gradient_energy_noncompact g u
  have hFweak : HasWeakRiemannianGradLp g (J u₀) (gradFun g F) := by
    have hw := weak_grad_of_lip_noncompact g hF
    refine ⟨hw.1, fun X hX => ?_⟩
    rw [hw.pairing_eq X hX]
    congr 1
    apply integral_congr_ae
    filter_upwards [hrep₀] with x hx
    rw [hx]
  have hsum : (J u : M → ℝ) =ᵐ[μ] fun x => J (u - u₀) x + J u₀ x := by
    have hsub : (J (u - u₀) : M → ℝ) =ᵐ[μ] fun x => J u x - J u₀ x := by
      rw [map_sub]
      exact Lp.coeFn_sub _ _
    filter_upwards [hsub] with x hx
    rw [hx]
    ring
  have hlin := hGu.ae_add_noncompact hG hFweak (Lp.memLp (J u))
    (Lp.memLp (J (u - u₀))) (Lp.memLp (J u₀)) hsum hGun hGn
    (memLp_metric_grad_compact_lipschitz g hF hFc)
  have hbu := hGu.ae_eq_gradFun_on_open (Lp.memLp (J u)) hGun hrep hU hb
  filter_upwards [ae_restrict_of_ae hlin, hbu, ae_restrict_mem (μ := μ) hU.measurableSet]
    with x hx hxb hxU
  have hfg : gradFun g F x = gradFun g f x := by
    rw [gradFun_def, gradFun_def, (hFf x hxU).mfderiv_eq]
    rfl
  rw [hxb, hfg] at hx
  exact (eq_sub_iff_add_eq).mpr hx.symm
end DifferentialGeometry
