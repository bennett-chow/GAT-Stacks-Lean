/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalLimit
import RicciFlow.VolumeDichotomy.ScalarClosedDiagonalSource
import RicciFlow.VolumeDichotomy.RecenteredComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Convergence
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCrossConvergence
import DifferentialGeometry.Geometry.Metric.Convergence.Scaling

/-! # Actual inner metric comparisons from the canonical-limit witness

The native cutoff extensions agree with the actual pulled-back source metric
on each retained compact neighborhood. The source-domain convergence therefore
controls their genuine covariant metric derivatives; no second geometric
convergence hypothesis is introduced.
-/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section NativeExtensions
variable {X : PointedFlowSeq (I := I)} {P : PointedRiemannianManifold (I := I)}
  {seq : ℕ → ℕ} (Φ : PointedCGHMaps X P seq)
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- Source-domain covariant convergence gives convergence of the actual native
metric extensions on every compact time window, without a new subsequence. -/
theorem source_convergence_controls_metric_extensions
    (R : SmoothRiemannianMetric I P.M) (G : ℝ → SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (co : SourceSpacetimeConvergenceData Φ (fun k =>
      SourceDomainMetricData.ofRestrictPullback (hsrc k)
        (fun _ => sourceMetricRestriction Φ R k) G))
    {K : Set P.M} (hK : IsCompact K) (p : ℕ) {a b : ℝ}
    (hwin : Icc a b ⊆ X.D.carrier) {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, K ⊆ bf.grow j ∧ ∀ t ∈ Icc a b,
      metricDerivNormSupOn K p (gSeqExt Φ R bf hsrc htgt j t) (G t) R < ε := by
  obtain ⟨j₁, hj₁⟩ := co.converges_on_windows K hK p a b hwin ε hε
  obtain ⟨j₂, hj₂⟩ := bf.grow_cover K hK
  refine ⟨max j₁ j₂, fun j hj => ?_⟩
  have hgrow := hj₂ j ((le_max_right j₁ j₂).trans hj)
  refine ⟨hgrow, fun t ht => ?_⟩
  rw [← ofRP_supOn_eq Φ R bf hsrc htgt j K p t (G t) G rfl hgrow]
  exact (hj₁ j ((le_max_left j₁ j₂).trans hj)).2 t ht

end NativeExtensions
end RicciFlow.VolumeDichotomy
