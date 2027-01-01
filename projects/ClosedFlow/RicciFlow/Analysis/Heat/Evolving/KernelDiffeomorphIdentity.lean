/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelPullback
import RicciFlow.Analysis.Heat.Evolving.KernelMetricCongr
import DifferentialGeometry.Geometry.Metric.Pullback.Local

/-! # The actual one-pole kernel identity under a diffeomorphism

The transported density is a proved full kernel. Uniqueness identifies it
with any supplied kernel of the canonical local pullback metric, including
positive-gap pairs at either outer slab face.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [CompactSpace N]

/-- Both kernels use ordinary Riemannian volume. The actual identity is a
conclusion of pullback and uniqueness; no density equation is supplied. -/
theorem IsEvolvingHeatKernel.one_pole_eq_of_diffeomorph
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {L : KernelFunction N}
    {a b s t : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) (hab : a < b) (Φ : N ≃ₘ⟮I, I⟯ M)
    (hL : IsEvolvingHeatKernel (fun r => localPullMetric (g r) Φ Φ.isLocalDiffeomorph) a b L)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (q y : N) :
    L q t y s = K (Φ q) t (Φ y) s := by
  have hmetric (r : ℝ) : localPullMetric (g r) Φ Φ.isLocalDiffeomorph =
      Diffeomorph.pullbackMetricCross (g r) Φ := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [localPullMetric_inner, Diffeomorph.pullbackMetricCross_inner]
  have htrans := (hK.pullbackCross hab hg Φ).congr_metric (fun r _ => hmetric r)
  exact (hL.unique htrans (x := ((t, q), (s, y))) ⟨has, hst, htb⟩).symm

end RicciFlow.Analysis.Heat.Evolving
