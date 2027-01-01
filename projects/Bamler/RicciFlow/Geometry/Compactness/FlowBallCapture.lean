/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Compactness.PointedBallCapture
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.HalfLine

/-! # Fixed signed test integrals under the same pointed metric convergence -/
set_option autoImplicit false
noncomputable section
open Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology CompactlySupported
namespace RicciFlow.Geometry.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedFlowSeq.{u, uE, uH} I}
  {P : PointedRiemannianManifold.{u, uE, uH} I} {subseq : ℕ → ℕ}
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- A fixed-slab flow convergence package supplies canonical metric
convergence on each of its slices, using its same maps and subsequence. -/
theorem exists_canonical_metric_convergence_of_flow
    (Phi : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Phi) (hSrc : SourceIsSigmaCompact Phi) (hTgt : TargetIsSigmaCompact Phi)
    {a b : ℝ} (co : FlowMetricConvergenceData Phi R bf hSrc hTgt a b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    let Psi := (Phi.compSubseq co.φ co.strictMono).atTimeWithMetric t (co.gInf t)
    ∃ C : MetricConvergenceData Psi,
      (∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Psi k) ∧
      (∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let Gseq : ℕ → SmoothRiemannianMetric I P.M :=
    fun k => gSeqExt Phi R bf hSrc hTgt (co.φ k) t
  have hconv : MetricCInfConvergenceOnCompacts Gseq (co.gInf t) R := by
    intro K hK p epsilon hepsilon
    obtain ⟨N, hN⟩ := co.convergence K hK p epsilon hepsilon
    exact ⟨N, fun k hk => hN k hk t ht⟩
  apply exists_canonicalMetricConvergenceData_of_metric_extension
    ((Phi.compSubseq co.φ co.strictMono).atTimeWithMetric t (co.gInf t)) Gseq
    (hconv.change_reference (co.gInf t))
  intro K hK
  have hG := co.strictMono.tendsto_atTop.eventually
    (DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.eventually_gSeqExt_eq_pullback
      Phi R bf hSrc hTgt K hK)
  filter_upwards [hG] with k hk
  obtain ⟨U, hU, hKU, hUsrc, hGk⟩ := hk
  exact ⟨U, hU, hKU, hUsrc, hGk t⟩

/-- Compact support in a fixed open limit ball lies eventually in the same
radius ball of each original flow slice, through the given pointed maps. -/
theorem eventually_image_compact_subset_same_ball_of_flow
    (Phi : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Phi) (hSrc : SourceIsSigmaCompact Phi) (hTgt : TargetIsSigmaCompact Phi)
    {a b : ℝ} (co : FlowMetricConvergenceData Phi R bf hSrc hTgt a b)
    {t : ℝ} (ht : t ∈ Icc a b)
    (hcomplete : RiemannianMetricComplete (co.gInf t))
    {K : Set P.M} (hK : IsCompact K) {rho : ℝ} (hrho : 0 < rho)
    (hKrho : K ⊆ riemannianBallOf (co.gInf t) P.basepoint rho) :
    ∀ᶠ k in atTop, K ⊆ Phi.source (co.φ k) ∧
      Phi.map (co.φ k) '' K ⊆
        riemannianBallOf ((X.term (subseq (co.φ k))).S.base.metric t)
          (X.term (subseq (co.φ k))).basepoint rho := by
  obtain ⟨C, _, href⟩ := exists_canonical_metric_convergence_of_flow
    Phi R bf hSrc hTgt co ht
  exact eventually_image_compact_subset_same_ball
    ((Phi.compSubseq co.φ co.strictMono).atTimeWithMetric t (co.gInf t)) C href
    hcomplete.complete hK hrho hKrho

end RicciFlow.Geometry.Compactness
