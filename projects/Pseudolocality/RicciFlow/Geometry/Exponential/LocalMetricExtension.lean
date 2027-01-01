/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Construction.CompactPerturbationCompleteness
import DifferentialGeometry.Topology.SigmaCompactOpen
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Complete model metric extensions with an arbitrary interior radius -/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Set TopologicalSpace DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A smooth metric on an open model domain has a complete global extension
agreeing exactly on any closed ball with a strictly larger ball in the domain.
The inner radius is arbitrary; there is no fixed-factor loss of coordinates. -/
theorem exists_complete_model_metric_extension
    (U : Opens E) [SigmaCompactSpace U]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) U) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hRU : Metric.ball (0 : E) R ⊆ U) :
    ∃ G : SmoothRiemannianMetric 𝓘(ℝ, E) E, RiemannianMetricComplete G ∧
      ∀ (x : E) (hx : x ∈ Metric.closedBall (0 : E) r) (v w : E),
        G.inner x v w = g.inner ⟨x, hRU (Metric.closedBall_subset_ball hrR hx)⟩ v w := by
  let χ : ContDiffBump (0 : E) := ⟨r, (r + R) / 2, hr, by linarith⟩
  have hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (χ : E → ℝ) := χ.contDiff.contMDiff
  have hχ01 (x : E) : χ x ∈ Icc (0 : ℝ) 1 := ⟨χ.nonneg, χ.le_one⟩
  have hχsupport : tsupport (χ : E → ℝ) ⊆ (U : Set E) := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by dsimp only [χ]; linarith)).trans hRU
  let G := euclideanMetric.bumpExtendOpen U g χ hχ hχ01 hχsupport
  refine ⟨G, RiemannianMetricComplete.bumpExtend_complete euclideanMetric
    euclideanMetric_complete U g χ hχ hχ01 hχsupport χ.hasCompactSupport, ?_⟩
  intro x hx v w
  exact bumpExtendOpen_eq_gU_on euclideanMetric U g χ hχ hχ01 hχsupport
    (Metric.closedBall (0 : E) r) (fun y hy => χ.one_of_mem_closedBall hy)
    ((Metric.closedBall_subset_ball hrR).trans hRU) x hx v w


attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Extending by a convex blend with the Euclidean metric preserves the
half-to-double comparison globally while keeping exact interior agreement. -/
theorem exists_complete_model_metric_extension_with_bounds
    (U : Opens E) [SigmaCompactSpace U]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) U) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hRU : Metric.ball (0 : E) R ⊆ U)
    (hbound : ∀ (x : U) (v : E),
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ g.inner x v v ∧ g.inner x v v ≤ 2 * ‖v‖ ^ 2) :
    ∃ G : SmoothRiemannianMetric 𝓘(ℝ, E) E, RiemannianMetricComplete G ∧
      (∀ (x : E) (hx : x ∈ Metric.closedBall (0 : E) r) (v w : E),
        G.inner x v w = g.inner ⟨x, hRU (Metric.closedBall_subset_ball hrR hx)⟩ v w) ∧
      ∀ (x v : E),
        (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G.inner x v v ∧ G.inner x v v ≤ 2 * ‖v‖ ^ 2 := by
  let χ : ContDiffBump (0 : E) := ⟨r, (r + R) / 2, hr, by linarith⟩
  have hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (χ : E → ℝ) := χ.contDiff.contMDiff
  have hχ01 (x : E) : χ x ∈ Icc (0 : ℝ) 1 := ⟨χ.nonneg, χ.le_one⟩
  have hχsupport : tsupport (χ : E → ℝ) ⊆ (U : Set E) := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by dsimp only [χ]; linarith)).trans hRU
  let G := euclideanMetric.bumpExtendOpen U g χ hχ hχ01 hχsupport
  refine ⟨G, RiemannianMetricComplete.bumpExtend_complete euclideanMetric
    euclideanMetric_complete U g χ hχ hχ01 hχsupport χ.hasCompactSupport, ?_, ?_⟩
  · intro x hx v w
    exact bumpExtendOpen_eq_gU_on euclideanMetric U g χ hχ hχ01 hχsupport
      (Metric.closedBall (0 : E) r) (fun y hy => χ.one_of_mem_closedBall hy)
      ((Metric.closedBall_subset_ball hrR).trans hRU) x hx v w
  · intro x v
    by_cases hx : x ∈ U
    · have heq := bumpExtendOpen_inner_of_mem euclideanMetric U g χ hχ hχ01 hχsupport
        x hx v v
      change G.inner x v v = _ at heq
      change G.inner x v v = χ x * g.inner ⟨x, hx⟩ v v +
        (1 - χ x) * inner ℝ v v at heq
      rw [real_inner_self_eq_norm_sq] at heq
      rw [heq]
      have hb := hbound ⟨x, hx⟩ v
      have hlo := mul_le_mul_of_nonneg_left hb.1 (χ.nonneg (x := x))
      have hhi := mul_le_mul_of_nonneg_left hb.2 (χ.nonneg (x := x))
      have hn := mul_nonneg (sub_nonneg.mpr (χ.le_one (x := x))) (sq_nonneg ‖v‖)
      constructor <;> nlinarith
    · have hn : x ∉ tsupport (χ : E → ℝ) := fun h => hx (hχsupport h)
      have heq := bumpExtendOpen_inner_of_notMem_tsupport euclideanMetric U g χ hχ hχ01
        hχsupport x hn v v
      change G.inner x v v = _ at heq
      change G.inner x v v = inner ℝ v v at heq
      rw [real_inner_self_eq_norm_sq] at heq
      rw [heq]
      constructor <;> nlinarith [sq_nonneg ‖v‖]

end RicciFlow.Geometry.Exponential
