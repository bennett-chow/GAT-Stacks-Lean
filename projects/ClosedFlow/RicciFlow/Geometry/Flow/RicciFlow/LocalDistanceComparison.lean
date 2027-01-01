/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalDistortion
import RicciFlow.Geometry.Metric.LocalDistanceComparison

/-!
# Closed-ball center-distance distortion on an actual local Ricci flow
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Topology ContDiff
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
/-- Exact local Ricci distortion of center distances, including the reference sphere. -/
theorem edist_le_exp_of_local_ricci_norm
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b K t t₀ R : ℝ} (hR : 0 < R) (p q : M)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hRic : ∀ s ∈ Icc a b, ∀ x,
      riemannianEDistOf (S.base.metric t₀) p x < ENNReal.ofReal R →
        Real.sqrt (normSq0S (S.base.metric s) x 2 (S.ricciAt s x)) ≤ K)
    (ht : t ∈ Icc a b) (ht₀ : t₀ ∈ Icc a b)
    (hq : riemannianEDistOf (S.base.metric t₀) p q ≤ ENNReal.ofReal R) :
    riemannianEDistOf (S.base.metric t) p q ≤
      ENNReal.ofReal (Real.exp (K*|t-t₀|)) * riemannianEDistOf (S.base.metric t₀) p q := by
  have h := riemannianEDistOf_le_of_local_quad_closed
    (S.base.metric t₀) (S.base.metric t) p q hR (Real.exp_pos (2*K*|t-t₀|)) hq
    (fun x hx v => metric_inner_le_exp_of_local_ricci_norm
      S hS hslab hreg hRic ht ht₀ hx v)
  rwa [←Real.exp_half,show 2*K*|t-t₀|/2 = K*|t-t₀| by ring] at h
end DifferentialGeometry.PDE.RicciFlow
