/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.LiftCompactFence
import RicciFlow.Geometry.Manifold.RadialGlobalInverse

/-! # A global C1 inverse from a complete reference metric

The target's actual global coordinates supply canonical radial paths. A lower
differential bound constructs compact fences for all their partial lifts in the
complete smooth source metric. Topological continuation and local inverse
regularity then give a global inverse of the same map. This is a C1 theorem;
it makes no unproved smoothing upgrade.
-/

noncomputable section
open Set Bundle
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E V Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {J : ModelWithCorners ℝ V H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [PreconnectedSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

/-- A C1 local diffeomorphism to a globally parametrized manifold has a global
C1 inverse if its differential has a uniform lower bound relative to a complete
smooth reference metric on the source. -/
theorem exists_C1_diffeomorph_of_complete_tangent_bound
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (h : SmoothRiemannianMetric J N) {F : M → N}
    (hF : IsLocalDiffeomorph I J 1 F) {C : ℝ} (hC : 0 ≤ C)
    (hlower : ∀ x : M, ∀ v : TangentSpace I x,
      Real.sqrt (g.inner x v v) ≤ C * Real.sqrt
        (h.inner (F x) (mfderiv I J F x v) (mfderiv I J F x v)))
    (c : Q ≃ₘ^1⟮𝓘(ℝ, Q), J⟯ N) (x0 : M) (hc : c 0 = F x0) :
    ∃ d : M ≃ₘ^1⟮I, J⟯ N, (d : M → N) = F := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  apply IsLocalDiffeomorph.exists_diffeomorph_of_radial_compact F hF c.toHomeomorph x0 hc
  intro y
  have hγ : ContMDiff 𝓘(ℝ, ℝ) J 1 (fun s : ℝ => c (s • c.symm y)) :=
    c.contMDiff.comp ((contDiff_id.smul contDiff_const).contMDiff)
  exact exists_compact_lift_fence_of_tangent_bound g hg h hF hC hlower hγ x0 0 1

end DifferentialGeometry.Geometry
