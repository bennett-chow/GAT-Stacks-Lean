/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.EntropyLimits
import RicciFlow.Geometry.Measure.Pullback
import RicciFlow.Analysis.Heat.Kernel.EuclideanEntropy
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
/-!
# Nash entropy convergence to the Euclidean Gaussian
ER-ENTROPY-liminf: the actual Euclidean isometry gives volume preservation and
the exact Gaussian moment. A nonpositive Nash entropy bound then squeezes the limit.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace DifferentialGeometry.Analysis.Parabolic.Euclidean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- The actual Gaussian density pulled back by a Euclidean isometry is a probability
with finite entropy potential and mean n/2. -/
private theorem euclidean_isometry_entropy_data
    (e : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E) {τ : ℝ} (hτ : 0 < τ) :
    let μ := riemannianVolumeMeasure (I := I) (M := M)
      (Diffeomorph.pullbackMetricCross euclideanMetric e)
    Integrable (fun x => heatKernel τ (e x)) μ ∧
    (∫ x, heatKernel τ (e x) ∂μ) = 1 ∧
    Integrable (fun x => (‖e x‖ ^ 2 / (4 * τ)) * heatKernel τ (e x)) μ ∧
    (∫ x, (‖e x‖ ^ 2 / (4 * τ)) * heatKernel τ (e x) ∂μ) =
      (Module.finrank ℝ E : ℝ) / 2 := by
  dsimp only
  have hp := Diffeomorph.measurePreserving_pullbackMetricCross euclideanMetric e
  rw [riemannianVolumeMeasure_euclideanMetric] at hp
  have hk := heatKernel_integrable_all_dimensions (V := E) hτ
  have hf := heatKernel_potential_integrable (V := E) hτ
  refine ⟨(hp.integrable_comp hk.aestronglyMeasurable).mpr hk, ?_,
    (hp.integrable_comp hf.aestronglyMeasurable).mpr hf, ?_⟩
  · rw [hp.integral_comp e.toHomeomorph.measurableEmbedding, integral_heatKernel hτ]
  · rw [hp.integral_comp e.toHomeomorph.measurableEmbedding
      (fun x : E => (‖x‖ ^ 2 / (4 * τ)) * heatKernel τ x), integral_heatKernel_potential hτ]
end DifferentialGeometry.Analysis.Parabolic.Euclidean
open Set Filter
open scoped Topology
universe u uE uH
namespace DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedFlowSeq.{u, uE, uH} (I := I)}
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact
private local instance : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩
private local instance (k : ℕ) : MeasurableSpace (X.term k).M := borel (X.term k).M
private local instance (k : ℕ) : BorelSpace (X.term k).M := ⟨rfl⟩
open DifferentialGeometry.Analysis.Parabolic.Euclidean
/-- With an actual Euclidean Gaussian limit, the nonpositive Nash entropies tend to zero.
The isometry supplies the limiting measure and exact Gaussian moment; no tail law is assumed. -/
theorem FlowMetricConvergenceData.tendsto_nashEntropy_zero_of_euclidean_limit
    (Phi : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Phi) (hSrc : SourceIsSigmaCompact Phi) (hTgt : TargetIsSigmaCompact Phi)
    (beta psi : ℝ) (co : FlowMetricConvergenceData Phi R bf hSrc hTgt beta psi)
    (t : ℝ) (ht : t ∈ Icc beta psi)
    (u f : ∀ k, (X.term (subseq (co.φ k))).M → ℝ)
    (e : P.M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E)
    (hmetric : Diffeomorph.pullbackMetricCross euclideanMetric e = co.gInf t)
    (τ C : ℝ) (hτ : 0 < τ) (hu : ∀ k, Measurable (u k))
    (hconv : TendstoLocallyUniformly (fun k y => u k (Phi.map (co.φ k) y))
      (fun y => heatKernel τ (e y)) atTop)
    (hueq : ∀ k x, u k x = Real.exp
      (-((Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * τ)) - f k x))
    (hbound : ∀ k x, -C ≤ f k x)
    (hui : ∀ k, Integrable (u k)
      (riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
        ((X.term (subseq (co.φ k))).S.base.metric t)))
    (hfi : ∀ k, Integrable (fun x => f k x * u k x)
      (riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
        ((X.term (subseq (co.φ k))).S.base.metric t)))
    (humass : ∀ k, (∫ x, u k x ∂riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
        ((X.term (subseq (co.φ k))).S.base.metric t)) = 1)
    (hupper : ∀ k, (∫ x, f k x * u k x
      ∂riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
        ((X.term (subseq (co.φ k))).S.base.metric t)) ≤
      (Module.finrank ℝ E : ℝ) / 2) :
    Tendsto (fun k => (∫ x, f k x * u k x
      ∂riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
        ((X.term (subseq (co.φ k))).S.base.metric t)) -
      (Module.finrank ℝ E : ℝ) / 2) atTop (𝓝 0) := by
  have hd := euclidean_isometry_entropy_data e hτ
  dsimp only at hd
  rw [hmetric] at hd
  have h := co.entropy_liminf Phi R bf hSrc hTgt beta psi t ht
    u f (fun x => heatKernel τ (e x)) (fun x => ‖e x‖ ^ 2 / (4 * τ))
    ((Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * τ)) C hu
    ((continuous_heatKernel τ).comp e.contMDiff.continuous) hconv hueq
    (fun x => heatKernel_eq_exp_potential hτ (e x)) hbound hui hfi humass
    hd.1 hd.2.2.1 hd.2.1
  rw [hd.2.2.2] at h
  have hh := Filter.tendsto_of_ereal_le_liminf_of_le h hupper
  simpa using hh.sub_const ((Module.finrank ℝ E : ℝ) / 2)
end DifferentialGeometry.CheegerGromovCompactness
