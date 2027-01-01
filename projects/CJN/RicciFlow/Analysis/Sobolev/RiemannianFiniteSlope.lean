/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RiemannianMinimalSlope
import RicciFlow.Analysis.Sobolev.RiemannianEnergyDomain

/-!
# Riemannian identification for compact Lipschitz and finite-energy functions

Compact Lipschitz functions have canonical relaxed slope equal almost everywhere
to their actual classical gradient norm. On proper Riemannian members, every
finite-energy L2 class has an actual L2 weak gradient and the same identification
holds for any such witness. The proof uses the actual scalar H1 image and weak
gradient uniqueness. It makes no equality claim for the unrelaxed neighborhood
Lipschitz constant of an arbitrary nonsmooth function.
-/

noncomputable section
open Set Metric Filter Bundle Manifold MeasureTheory
open scoped NNReal ENNReal Manifold ContDiff Topology
namespace RicciFlow.Analysis.Sobolev
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
open Analysis.Parabolic.TensorSpectral Integral.L2 Tensor0SBundle
open Analysis.Sobolev.IntrinsicLp Analysis.Sobolev.Chart
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem weakGrad_of_ae_eq_scalarH1
    (g : SmoothRiemannianMetric I M) (u : TensorH1Compl g 0 0) {f : M → ℝ}
    (hf : (tensorH1ScalarLpNoncompact g u : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] f)
    {G : ∀ x : M, TangentSpace I x} (hG : HasWeakRiemannianGradLp g f G) :
    HasWeakRiemannianGradLp g (tensorH1ScalarLpNoncompact g u) G := by
  refine ⟨hG.1, fun X hX => ?_⟩
  rw [hG.pairing_eq X hX]
  congr 1
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  rw [hx]

theorem minimalRelaxedSlope_compact_lipschitz_ae_eq
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {f : M → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K f) (hc : HasCompactSupport f)
    (hf : MemLp f 2 (riemannianVolumeMeasure I M g)) :
    ∃ hu : cheegerEnergy (riemannianVolumeMeasure I M g) (hf.toLp f) ≠ (∞ : ℝ≥0∞),
      ∀ᵐ x ∂riemannianVolumeMeasure I M g,
        minimalRelaxedSlope (hf.toLp f) hu x = Real.sqrt (normGradSqFun g f x) := by
  have hLf : ∀ x y, edist (f x) (f y) ≤ (K : ℝ≥0∞) * riemannianEDistOf g x y := by
    intro x y
    simpa only [← hmetric] using hLip x y
  obtain ⟨v, hv⟩ := exists_tensorH1_of_compact_lipschitz g hLf hc
  have hclass : tensorH1ScalarLpNoncompact g v = hf.toLp f :=
    Lp.ext (hv.trans hf.coeFn_toLp.symm)
  have hu : cheegerEnergy (riemannianVolumeMeasure I M g) (hf.toLp f) ≠ (∞ : ℝ≥0∞) := by
    rw [← hclass]
    exact cheegerEnergy_tensorH1ScalarLp_ne_top g hmetric v
  refine ⟨hu, ?_⟩
  have hweak := weakGrad_of_ae_eq_scalarH1 g v hv (weak_grad_of_lip_noncompact g hLf)
  have hh := minimalRelaxedSlope_tensorH1_ae_eq g hmetric v hweak
    (memLp_metric_grad_compact_lipschitz g hLf hc)
  simpa only [hclass, normGradSqFun_def] using hh

section Proper
variable [ProperSpace M]

theorem exists_weakGradient_of_cheegerEnergy_ne_top
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (u : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hu : cheegerEnergy (riemannianVolumeMeasure I M g) u ≠ (∞ : ℝ≥0∞)) :
    ∃ G : ∀ x : M, TangentSpace I x, HasWeakRiemannianGradLp g u G ∧
      MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
        (riemannianVolumeMeasure I M g) ∧
      ∀ᵐ x ∂riemannianVolumeMeasure I M g,
        minimalRelaxedSlope u hu x = Real.sqrt (g.inner x (G x) (G x)) := by
  obtain ⟨v, hv⟩ := (cheegerEnergy_lt_top_iff_mem_range_tensorH1ScalarLp g hmetric u).mp
    (lt_top_iff_ne_top.mpr hu)
  obtain ⟨G, hG, hGn, he⟩ := exists_weakGradient_minimalRelaxedSlope g hmetric v
  refine ⟨G, ?_, hGn, ?_⟩
  · simpa only [hv] using hG
  · have hh := minimalRelaxedSlope_tensorH1_ae_eq g hmetric v hG hGn
    simpa only [hv] using hh

theorem minimalRelaxedSlope_ae_eq_weakGradientNorm
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (u : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hu : cheegerEnergy (riemannianVolumeMeasure I M g) u ≠ (∞ : ℝ≥0∞))
    {G : ∀ x : M, TangentSpace I x} (hG : HasWeakRiemannianGradLp g u G)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g)) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      minimalRelaxedSlope u hu x = Real.sqrt (g.inner x (G x) (G x)) := by
  obtain ⟨G', hG', hGn', he⟩ := exists_weakGradient_of_cheegerEnergy_ne_top g hmetric u hu
  have hGG := hG'.ae_eq_noncompact hG (Lp.memLp u) hGn' hGn
  filter_upwards [he, hGG] with x hx hy
  exact hx.trans (by rw [hy])

end Proper
end RicciFlow.Analysis.Sobolev
