/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.ClosedSlabLocalExtension
import RicciFlow.Geometry.Metric.Family.JointPullback
import DifferentialGeometry.Geometry.Metric.Euclidean
import DifferentialGeometry.Geometry.Metric.Family.Product
import DifferentialGeometry.Geometry.Metric.Construction.Immersion

/-! # Retaining actual endpoint witnesses in the induced compact family

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `locallySmoothOn_immersionInducedMetric_prod` from
private `metricCLMSection_jointContMDiffOn_prod_real_pullback` in
`Geometry/Flow/RicciFlow/Solution/ProductQuotient.lean`. Changes: the opening step of the proof
(smoothness of the Euclidean factor) is taken over, for the metric induced by an immersion `f : N →
M × ℝ` in place of the pullback under a diffeomorphism.
-/

noncomputable section
open Bundle Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Metric.Family
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ E] in
/-- Actual local endpoint extensions survive a fixed smooth pullback, on the
same nondegenerate closed interval and for the same metric family. -/
theorem locallySmoothOn_of_pullback_inner
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (hg : LocallySmoothOn g (Icc a b))
    (G : ℝ → SmoothRiemannianMetric J N) (f : N → M) (hf : ContMDiff J I ∞ f)
    (hinner : ∀ t ∈ Icc a b, ∀ x (v w : TangentSpace J x),
      (G t).inner x v w = (g t).inner (f x)
        (mfderiv J I f x v) (mfderiv J I f x w)) :
    LocallySmoothOn G (Icc a b) :=
  locallySmoothOn_of_jointContMDiffOn_closed G hab
    (jointContMDiffOn_of_pullback_inner g (Icc a b) hg.contMDiffOn G f hf hinner)

variable [T2Space M] [T2Space N]

/-- The original endpoint witnesses supply endpoint witnesses for the actual
metric induced by a fixed immersion into the product with a Euclidean line. -/
theorem locallySmoothOn_immersionInducedMetric_prod
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (hg : LocallySmoothOn g (Icc a b))
    {f : N → M × ℝ} (hf : IsImmersion J (I.prod 𝓘(ℝ, ℝ)) ∞ f) :
    LocallySmoothOn
      (fun t => immersionInducedMetric ((g t).prod (euclideanMetric (E := ℝ))) hf)
      (Icc a b) := by
  have heuc : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) ∞
      (fun p : ℝ × ℝ => (⟨p.2, (euclideanMetric (E := ℝ)).inner p.2⟩ :
        TotalSpace (ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
          (fun x => TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ)))
      (Icc a b ×ˢ univ) :=
    ((euclideanMetric (E := ℝ)).contMDiff.comp contMDiff_snd).contMDiffOn
  have hprod := metricCLMSection_jointContMDiffOn_prod g
    (fun _ => euclideanMetric (E := ℝ)) (Icc a b) hg.contMDiffOn heuc
  apply locallySmoothOn_of_jointContMDiffOn_closed _ hab
  apply jointContMDiffOn_of_pullback_inner
    (fun t => (g t).prod (euclideanMetric (E := ℝ))) (Icc a b) hprod
    (fun t => immersionInducedMetric ((g t).prod (euclideanMetric (E := ℝ))) hf)
    f hf.contMDiff
  intro t _ x v w
  exact immersionInducedMetric_inner _ hf x v w
end RicciFlow.Geometry.Metric.Family
