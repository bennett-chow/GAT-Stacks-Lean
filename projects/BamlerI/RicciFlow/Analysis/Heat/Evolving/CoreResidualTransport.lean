/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.CoreTestLaplacian
import RicciFlow.Analysis.Heat.Evolving.CompactFixedPoleResidual

/-! # Exact residual transport of the fixed signed prototype -/
noncomputable section
open Set Function Manifold DifferentialGeometry Filter
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

/-- A fixed geometric core preserves the actual one-sided time derivative and
actual spatial Laplacian, hence the fixed-pole residual with its original sign. -/
theorem fixedPoleResidual_core_transport
    (g : ℝ → SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric J N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    {u : ℝ → M → ℝ} {s b r : ℝ}
    (hmetric : Diffeomorph.pullbackMetricCross ((G r).restrictOpen V) Φ =
      (g r).restrictOpen U)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u r)) (hc : HasCompactSupport (u r))
    (hs : tsupport (u r) ⊆ U) :
    let q := fun t => (Subtype.val : V → N).extend
      (fun y : V => u t (Φ.symm y).val) 0
    ∀ x : U, fixedPoleResidual G q s b (Φ x).val r =
      fixedPoleResidual g u s b x.val r := by
  classical
  intro q x
  have heq : (fun t => q t (Φ x).val) = fun t => u t x.val := by
    funext t
    simp only [q, Subtype.val_injective.extend_apply, Φ.symm_apply_apply]
  have hl := RicciFlow.Geometry.Metric.laplacian_core_test_transport
    (g r) (G r) U V Φ hmetric hu hc hs x
  dsimp only [fixedPoleResidual, sliceLaplacian]
  rw [heq, hl]

/-- The same numerical residual bound holds on the whole target. Outside the
retained core the actual zero extension has zero time derivative and Laplacian. -/
theorem abs_fixedPoleResidual_core_transport_le
    (g : ℝ → SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric J N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    {u : ℝ → M → ℝ} {s b r A : ℝ}
    (hmetric : Diffeomorph.pullbackMetricCross ((G r).restrictOpen V) Φ =
      (g r).restrictOpen U)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u r)) (hc : HasCompactSupport (u r))
    (hs : tsupport (u r) ⊆ U) (hA : 0 ≤ A)
    (hbound : ∀ x, |fixedPoleResidual g u s b x r| ≤ A) :
    let q := fun t => (Subtype.val : V → N).extend
      (fun y : V => u t (Φ.symm y).val) 0
    ∀ y, |fixedPoleResidual G q s b y r| ≤ A := by
  classical
  intro q y
  by_cases hy : y ∈ V
  · have hl := fixedPoleResidual_core_transport g G U V Φ hmetric (s := s) (b := b) hu hc hs
      (Φ.symm ⟨y, hy⟩)
    simp only [Φ.apply_symm_apply] at hl
    exact (congrArg abs hl).trans_le (hbound _)
  · have hnot : ¬ ∃ z : V, z.val = y := by
      rintro ⟨z, rfl⟩
      exact hy z.property
    have ht : (fun t => q t y) = fun _ => (0 : ℝ) := by
      funext t
      exact Function.extend_apply' _ _ _ hnot
    have hq := RicciFlow.Topology.Manifold.smooth_compact_core_test_transport U V Φ hu hc hs
    have hloc : q r =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (hq.2.2.1 h))
    have hl := (laplacian_gradient_eq_zero_of_eventuallyEq_const
      (LeviCivita (G r)) (G r) hloc).1
    dsimp only [fixedPoleResidual, sliceLaplacian]
    have hd : derivWithin (fun _ : ℝ => (0 : ℝ)) (Icc s b) r = 0 :=
      congrFun (derivWithin_const (𝕜 := ℝ) (c := (0 : ℝ)) (s := Icc s b)) r
    rw [ht, hd, hl, sub_self, abs_zero]
    exact hA

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
