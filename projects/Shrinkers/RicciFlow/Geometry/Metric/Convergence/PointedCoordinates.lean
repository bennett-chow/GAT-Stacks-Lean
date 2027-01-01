/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.DomainMetric

/-! # Canonical pointed convergence in fixed coordinates on a common tail -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Metric
universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- Canonical pointed metric convergence transfers to the actual pullback
metrics in any fixed global coordinates, restricted to an open domain captured
on one common tail. The original pointed maps and subsequence are preserved. -/
theorem metric_convergence_of_fixed_pointed_pullback
    {X : PointedRiemannianSeq.{u} I} {P : PointedRiemannianManifold.{u} I} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps X P f) (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (e : E ≃ₘ⟮𝓘(ℝ, E), I⟯ P.M) (U : Opens E) (N : ℕ)
    (hsource : ∀ i, e '' (U : Set E) ⊆ F.source (i + N))
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) U)
    (hmetric : ∀ i (x : U) (v w : TangentSpace 𝓘(ℝ, E) x),
      (G i).inner x v w = (X.obj (f (i + N))).metric.inner (F.map (i + N) (e x))
        (mfderiv 𝓘(ℝ, E) I (fun y : U => F.map (i + N) (e y)) x v)
        (mfderiv 𝓘(ℝ, E) I (fun y : U => F.map (i + N) (e y)) x w)) :
    MetricCInfConvergenceOnCompacts G
      ((Diffeomorph.pullbackMetricCross P.metric e).restrictOpen U)
      ((Diffeomorph.pullbackMetricCross P.metric e).restrictOpen U) := by
  have heq (i : ℕ) : G i = immersionInducedMetric (X.obj (f (i + N))).metric
      (pointedMaps_restrict_isSmoothEmbedding F e U (i + N) (hsource i)).isImmersion := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [immersionInducedMetric_inner]
    exact hmetric i x v w
  intro K hK p ε hε
  have hKimage : IsCompact (e '' ((Subtype.val : U → E) '' K)) :=
    (hK.image continuous_subtype_val).image e.continuous
  obtain ⟨n, hn⟩ := C.converges _ hKimage p ε hε
  refine ⟨n, fun i hi => ?_⟩
  rw [heq i, canonicalSource_fixedDomain_sup_eq F e U (i + N) (hsource i),
    ← hcanonical (i + N)]
  exact (hn (i + N) (by omega)).2

end RicciFlow.Geometry.Metric
