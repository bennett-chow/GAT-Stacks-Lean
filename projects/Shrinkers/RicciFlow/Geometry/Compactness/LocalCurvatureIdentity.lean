/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.TensorConvergence
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback

/-! # Curvature identities pass through local pullback metric convergence -/
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Compactness
universe u v uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Exact curvature normalization at a marked point is preserved under
actual C2 local pullback convergence, using the same eventually defined maps. -/
theorem curvature_eq_of_eventual_local_pullback_convergence
    (P : ℕ → Type v) [∀ i, TopologicalSpace (P i)] [∀ i, ChartedSpace H (P i)]
    [∀ i, IsManifold I ∞ (P i)] [∀ i, T2Space (P i)]
    (h : ∀ i, SmoothRiemannianMetric I (P i))
    (g R : SmoothRiemannianMetric I M) (N : ℕ)
    (φ : ∀ i, N ≤ i → M → P i)
    (hφ : ∀ i (hi : N ≤ i), IsLocalDiffeomorph I I ∞ (φ i hi))
    (x : M)
    (hconv : ∀ ε : ℝ, 0 < ε → ∃ i0 : ℕ, ∀ i ≥ i0, ∃ hi : N ≤ i,
      metricDerivNormSupOn {x} 2 (localPullMetric (h i) (φ i hi) (hφ i hi)) g R < ε)
    {C : ℝ}
    (heq : ∀ᶠ i in atTop, ∀ hi : N ≤ i, curvDerivNorm 0 (h i) (φ i hi x) = C) :
    curvDerivNorm 0 g x = C := by
  let G : ℕ → SmoothRiemannianMetric I M := fun i =>
    localPullMetric (h (i + N)) (φ (i + N) (Nat.le_add_left _ _))
      (hφ (i + N) (Nat.le_add_left _ _))
  have hc : MetricCPConvergenceOn {x} 2 G g R := by
    intro ε hε
    obtain ⟨i0, hi0⟩ := hconv ε hε
    refine ⟨i0, fun i hi => ?_⟩
    obtain ⟨hNi, hb⟩ := hi0 (i + N) (hi.trans (Nat.le_add_right _ _))
    exact hb
  have hevent : (fun i => curvDerivNorm 0 (G i) x) =ᶠ[atTop] fun _ => C := by
    filter_upwards [(tendsto_add_atTop_nat N).eventually heq] with i hi
    change curvDerivNorm 0 (localPullMetric _ _ _) x = C
    rw [curvDerivNorm_localPullMetric]
    exact hi (Nat.le_add_left _ _)
  exact tendsto_nhds_unique
    (hc.tendsto_curvDerivNorm_zero isCompact_singleton (mem_singleton x))
    (tendsto_const_nhds.congr' hevent.symm)

end RicciFlow.Geometry.Compactness
