/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Compactness.LocalCurvatureIdentity
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Maps

/-! # Exact terminal curvature normalization under the same pointed maps -/
set_option autoImplicit false
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

/-- Terminal curvature normalization is retained at the pointed basepoint.
The local maps are explicitly the restrictions of the same pointed maps. -/
theorem terminal_base_curvature_eq_of_local_convergence
    {X : PointedRiemannianSeq.{u, uE, uH} I} {P : PointedRiemannianManifold.{u, uE, uH} I}
    {f : ℕ → ℕ} (F : PointedRiemannianConvergenceMaps X P f)
    (V : Opens P.M) (hbase : P.basepoint ∈ V) (N : ℕ)
    (φ : ∀ i, N ≤ i → V → (X.obj (f i)).M)
    (hφ : ∀ i (hi : N ≤ i), IsLocalDiffeomorph I I ∞ (φ i hi))
    (hmap : ∀ i (hi : N ≤ i) (z : V), φ i hi z = F.map i z)
    (g : ∀ i, SmoothRiemannianMetric I (X.obj i).M)
    (G : SmoothRiemannianMetric I P.M)
    (hconv : ∀ ε : ℝ, 0 < ε → ∃ i0 : ℕ, ∀ i ≥ i0, ∃ hi : N ≤ i,
      metricDerivNormSupOn {(⟨P.basepoint, hbase⟩ : V)} 2
        (localPullMetric (g (f i)) (φ i hi) (hφ i hi))
        (G.restrictOpen V) (P.metric.restrictOpen V) < ε)
    {C : ℝ} (hnorm : ∀ᶠ i in atTop, curvDerivNorm 0 (g (f i)) (X.obj (f i)).basepoint = C) :
    curvDerivNorm 0 G P.basepoint = C := by
  have heq := curvature_eq_of_eventual_local_pullback_convergence
    (fun i => (X.obj (f i)).M) (fun i => g (f i))
    (G.restrictOpen V) (P.metric.restrictOpen V) N φ hφ ⟨P.basepoint, hbase⟩ hconv
    (hnorm.mono fun i hi hNi => by
      rw [hmap]
      have hb : F.map i P.basepoint = (X.obj (f i)).basepoint := F.basepoint_map i
      simpa only [hb] using hi)
  simpa only [curvDerivNorm_restrictOpen] using heq

end RicciFlow.Geometry.Compactness
