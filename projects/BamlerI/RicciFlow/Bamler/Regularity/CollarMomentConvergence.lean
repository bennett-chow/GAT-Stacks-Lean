/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CollarMoments
import RicciFlow.Geometry.Compactness.Pointed.CollarEndpoints
import RicciFlow.Geometry.Curvature.Bounds.RicciTensorNorm
import RicciFlow.Geometry.Metric.Family.UniformSecondMoments
import RicciFlow.Geometry.Metric.Family.EndpointRegularity

/-! # Uniform collar moments from pointed smooth convergence

This closes the geometric producer and finite-prefix obligations of
`ER-REG-collar-moment` / `lem:collar-kernel-moment`. The metrics, maps,
Ricci tensors, and conjugate kernel probabilities are the actual ones.
The compact source set and entire closed time window share one bound.
-/

set_option autoImplicit false
noncomputable section
open Set Filter TopologicalSpace Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Transport
open scoped ContDiff Topology
namespace RicciFlow.Bamler.Regularity
universe u uP uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact PointedFlowData.t2TangentBundle
variable {X : PointedFlowSeq.{u, uE, uH} I}
  {P : PointedRiemannianManifold.{uP, uE, uH} I} {subseq : ℕ → ℕ}
  [PreconnectedSpace P.M] [∀ i, CompactSpace (X.term (subseq i)).M]
  [∀ i, PreconnectedSpace (X.term (subseq i)).M]
private local instance (i : ℕ) : MeasurableSpace (X.term (subseq i)).M :=
  borel (X.term (subseq i)).M
private local instance (i : ℕ) : BorelSpace (X.term (subseq i)).M := ⟨rfl⟩

/-- Full all-index collar-moment estimate. Positive-dimensional connected closed
flows converge on the collar by time-independent pointed embeddings. The same
actual supplied kernel is used at every stage, including its terminal Dirac
measure. No curvature, distance, or moment bound is an input. -/
theorem exists_uniform_kernel_secondMoment_bound_of_collar_convergence
    (Φ : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (G : ℝ → SmoothRiemannianMetric I P.M)
    (hc : SourceSpacetimeConvergenceData Φ (Φ.fixedReferenceMetricData R G))
    {a₀ b₀ θ b : ℝ} (hgap : θ < b) (ha : a₀ ≤ θ) (hb : b ≤ b₀)
    (hslab : Icc a₀ b₀ ⊆ X.D.carrier) (hreg : Ioo a₀ b₀ ⊆ X.D.regular)
    (hg : ∀ i, MetricFamilyLocallySmoothOn (X.term (subseq i)).S.family.metric a₀ b₀)
    (hG : tensor0SFamilyContinuousOnSet (I := I) (M := P.M) 2 (Icc θ b)
      (fun t x => metricTensorField (G t) x))
    (kernel : ∀ i, KernelFunction (X.term (subseq i)).M)
    (hkernel : ∀ i, IsEvolvingHeatKernel (X.term (subseq i)).S.family.metric a₀ b₀ (kernel i))
    {K : Set P.M} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ t (ht : t ∈ Icc θ b), ∀ x ∈ K,
      (∫ y, (riemannianEDistOf ((X.term (subseq i)).S.family.metric t)
        (Φ.map i x) y).toReal ^ 2
        ∂(conjugateKernelProbability (X.term (subseq i)).S.family.metric (kernel i)
          (hkernel i) (ha.trans ht.1) ht.2 hb (X.term (subseq i)).basepoint :
          Measure (X.term (subseq i)).M)) ≤ C := by
  classical
  have hsub : Icc θ b ⊆ Icc a₀ b₀ := Icc_subset_Icc ha hb
  have hwin := hsub.trans hslab
  have hloc (i : ℕ) :
      MetricFamilyLocallySmoothOn (X.term (subseq i)).S.family.metric θ b :=
    RicciFlow.Geometry.Metric.Family.LocallySmoothOn.mono (hg i) hsub
  obtain ⟨r, A, hr, hA, hcurv⟩ :=
    Φ.exists_eventually_curvature_bound_on_terminal_ball_endpoints R G hc hgap.le hloc hwin hG
  obtain ⟨L, hL, hdist⟩ :=
    Φ.exists_eventually_uniform_distance_bound R G hc hwin hG hK
  let Λ : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 * A
  have hΛ : 0 ≤ Λ := by dsimp only [Λ]; positivity
  let B : ℝ :=
    (L + (localKernelLocationConstant (Module.finrank ℝ E) (r / Real.sqrt (b-θ))
      (Λ*(b-θ)) + Real.sqrt (4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2)) *
      Real.sqrt (b-θ)) ^ 2
  let μ : ∀ i, ℝ → ProbabilityMeasure (X.term (subseq i)).M := fun i t =>
    if ht : t ∈ Icc θ b then
      conjugateKernelProbability (X.term (subseq i)).S.family.metric (kernel i)
        (hkernel i) (ha.trans ht.1) ht.2 hb (X.term (subseq i)).basepoint
    else (Measure.dirac (X.term (subseq i)).basepoint).toProbabilityMeasure
  have htail : ∃ B' : ℝ, ∀ᶠ i in atTop, ∀ t ∈ Icc θ b, ∀ z ∈ Φ.map i '' K,
      (∫ y, (riemannianEDistOf ((X.term (subseq i)).S.family.metric t) z y).toReal ^ 2
        ∂(μ i t : Measure (X.term (subseq i)).M)) ≤ B' := by
    refine ⟨B, ?_⟩
    filter_upwards [hcurv, hdist] with i hci hdi
    intro t ht z hz
    obtain ⟨x, hx, rfl⟩ := hz
    have hRic (s : ℝ) (hs : s ∈ Icc θ b) (y : (X.term (subseq i)).M)
        (hy : riemannianEDistOf ((X.term (subseq i)).S.base.metric b)
          (X.term (subseq i)).basepoint y < ENNReal.ofReal r) :
        Real.sqrt (normSq0S ((X.term (subseq i)).S.base.metric s) y 2
          ((X.term (subseq i)).S.ricciAt s y)) ≤ Λ :=
      (sqrt_normSq_metricRicci_le_curvDerivNorm _ y).trans
        (mul_le_mul_of_nonneg_left (hci s hs y hy) (sq_nonneg _))
    have hz : (riemannianEDistOf ((X.term (subseq i)).S.base.metric t)
        (Φ.map i x) (X.term (subseq i)).basepoint).toReal ≤ L := by
      rw [riemannianEDistOf_comm]
      exact ENNReal.toReal_le_of_le_ofReal hL.le (hdi t ht x hx)
    have h := kernel_secondMoment_le_of_terminal_geometry
      (X.term (subseq i)).S (X.term (subseq i)).isSolution hgap hr hΛ hL.le
      hslab hreg (hg i) ha hb (X.term (subseq i)).basepoint hRic
      (kernel i) (hkernel i) t ht (Φ.map i x) hz
    simpa only [μ, dite_eq_left ht, B, SolutionOn.family_metric] using h
  obtain ⟨C, hC, hc⟩ := exists_uniform_secondMoment_bound_of_eventually hloc hgap.le
    (fun i => Φ.map i '' K) μ htail
  refine ⟨C, hC, fun i t ht x hx => ?_⟩
  simpa only [μ, dite_eq_left ht] using hc i t ht (Φ.map i x) ⟨x, hx, rfl⟩

end RicciFlow.Bamler.Regularity
