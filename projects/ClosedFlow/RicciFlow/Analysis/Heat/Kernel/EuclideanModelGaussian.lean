/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Kernel.EuclideanGaussianIdentification
import RicciFlow.Geometry.Measure.Pullback
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean

/-!
# Gaussian identification through an actual Euclidean metric isometry

A single global diffeomorphism pulling the Euclidean metric back to the given
metric transports the original heat density, its intrinsic equation, actual
volume and extended distance moment. The Euclidean classifier then identifies
that same density. No entropy assumption or independently chosen limit occurs.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold ENNReal

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

variable {E H M V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- A nonnegative classical heat density on an actual Euclidean metric model
is the Gaussian centered at the original point. Its actual Riemannian mass
and extended squared-distance moment produce the Dirac trace; the given
metric isometry supplies every measure, distance and differential transport.
Boundedness is required only on closed strictly positive time intervals. -/
theorem eq_heatKernel_of_euclidean_isometry_secondMoment
    (g : SmoothRiemannianMetric I M) (e : M ≃ₘ⟮I, 𝓘(ℝ, V)⟯ V)
    (hmetric : Diffeomorph.pullbackMetricCross euclideanMetric e = g)
    {T C : ℝ} (hT : 0 < T) (hC : 0 ≤ C) {v : ℝ → M → ℝ} (p : M)
    (hc : ContinuousOn (Function.uncurry v) (Ioo 0 T ×ˢ univ))
    (hsp : ∀ t ∈ Ioo 0 T, ContMDiff I 𝓘(ℝ, ℝ) 2 (v t))
    (heq : ∀ t ∈ Ioo 0 T, ∀ x,
      HasDerivAt (fun r => v r x) (laplacian (LeviCivita g) g (v t) x) t)
    (hnonneg : ∀ t ∈ Ioo 0 T, ∀ x, 0 ≤ v t x)
    (hmass : ∀ t ∈ Ioo 0 T,
      (∫⁻ x, ENNReal.ofReal (v t x) ∂riemannianVolumeMeasure I M g) = 1)
    (hbound : ∀ a b : ℝ, 0 < a → a ≤ b → b < T →
      ∃ B : ℝ, ∀ t ∈ Icc a b, ∀ x, |v t x| ≤ B)
    (hmoment : ∀ t ∈ Ioo 0 T,
      (∫⁻ y, riemannianEDistOf g p y ^ 2 * ENNReal.ofReal (v t y)
        ∂riemannianVolumeMeasure I M g) ≤ ENNReal.ofReal (C * t)) :
    ∀ t ∈ Ioo 0 T, ∀ x, v t x = heatKernel t (e x - e p) := by
  let w : ℝ → V → ℝ := fun t z => v t (e.symm z)
  have hp : MeasurePreserving e (riemannianVolumeMeasure I M g) volume := by
    have h := Diffeomorph.measurePreserving_pullbackMetricCross euclideanMetric e
    simpa only [hmetric, riemannianVolumeMeasure_euclideanMetric] using h
  have hemb : MeasurableEmbedding (e : M → V) :=
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hdist (y : M) : riemannianEDistOf g p y = edist (e p) (e y) := by
    rw [← hmetric, riemannianEDistOf_pullbackMetricCross]
    change riemannianEDistOf (standardEuclideanMetric V) (e p) (e y) = _
    exact riemannianEDistOf_standardEuclideanMetric _ _
  have hwc : ContinuousOn (Function.uncurry w) (Ioo 0 T ×ˢ univ) := by
    exact hc.comp (continuous_fst.prodMk
      (e.symm.continuous.comp continuous_snd)).continuousOn
      (fun z hz => ⟨hz.1, mem_univ _⟩)
  have hwsp : ∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (w t) := by
    intro t ht
    exact contMDiff_iff_contDiff.mp
      ((hsp t ht).comp (e.symm.contMDiff.of_le (by decide)))
  have hback : Diffeomorph.pullbackMetricCross g e.symm = euclideanMetric :=
    Diffeomorph.pullbackMetricCross_symm_eq_iff.mp hmetric
  have hweq : ∀ t ∈ Ioo 0 T, ∀ z,
      HasDerivAt (fun r => w r z) (Laplacian.laplacian (w t) z) t := by
    intro t ht z
    have hl := laplacian_pullbackCross g e.symm
      ((hsp t ht).contMDiffAt (x := e.symm z))
    rw [hback] at hl
    have hEuclidean : laplacian (LeviCivita euclideanMetric) euclideanMetric
        (v t ∘ e.symm) z = Laplacian.laplacian (w t) z := by
      simpa only [w, Function.comp_def] using!
        laplacian_euclideanMetric_of_contDiff_two (hwsp t ht) z
    have hd := heq t ht (e.symm z)
    rw [← hl, hEuclidean] at hd
    exact hd
  have hwmass : ∀ t ∈ Ioo 0 T, (∫⁻ z, ENNReal.ofReal (w t z)) = 1 := by
    intro t ht
    have h := hp.lintegral_comp_emb hemb (fun z => ENNReal.ofReal (w t z))
    simpa only [w, e.symm_apply_apply, hmass t ht] using h.symm
  have hwmoment : ∀ t ∈ Ioo 0 T,
      (∫⁻ z, ENNReal.ofReal (dist z (e p) ^ 2)
        ∂volume.withDensity (fun z => ENNReal.ofReal (w t z))) ≤ ENNReal.ofReal (C * t) := by
    intro t ht
    have hdmeas : Measurable (fun z : V => ENNReal.ofReal (dist z (e p) ^ 2)) :=
      ((continuous_id.dist continuous_const).pow 2).measurable.ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul volume
      (hwsp t ht).continuous.measurable.ennreal_ofReal
      hdmeas]
    have h := hp.lintegral_comp_emb hemb (fun z =>
      ENNReal.ofReal (w t z) * ENNReal.ofReal (dist z (e p) ^ 2))
    simp only [Pi.mul_apply]
    rw [← h]
    simpa only [w, e.symm_apply_apply, hdist,
      edist_dist, ENNReal.ofReal_pow dist_nonneg, dist_comm, mul_comm] using hmoment t ht
  have hwb : ∀ a b : ℝ, 0 < a → a ≤ b → b < T →
      ∃ B : ℝ, ∀ t ∈ Icc a b, ∀ z, |w t z| ≤ B := by
    intro a b ha hab hb
    obtain ⟨B, hB⟩ := hbound a b ha hab hb
    exact ⟨B, fun t ht z => hB t ht (e.symm z)⟩
  have hclass := eq_heatKernel_of_secondMoment hT hC (e p) hwc hwsp hweq
    (fun t ht z => hnonneg t ht (e.symm z)) hwmass hwb hwmoment
  intro t ht x
  simpa only [w, e.symm_apply_apply] using hclass t ht (e x)

end DifferentialGeometry.Analysis.Parabolic.Euclidean
