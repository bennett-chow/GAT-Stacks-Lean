/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.WhitneyTests

/-! A single smooth finite-dimensional comparison followed by a fixed target retraction. -/
noncomputable section
open Manifold Metric Set Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
variable {n : ℕ} [NeZero (Module.finrank ℝ (Coordinates n))] {N : Type*}
  [MetricSpace N] [ChartedSpace (Coordinates n) N] [IsManifold (𝓡 n) ∞ N] [SigmaCompactSpace N]
  {J : Type*} [Finite J] {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
  [∀ i, ConnectedSpace (M i)] [∀ i, SigmaCompactSpace (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)}

/-- The comparison functions on the approximants are defined on the entire original
manifolds, and in a neighborhood of the compact the limiting retraction recovers the identity. -/
theorem RegularChartFamily.exists_comparison_retraction (C : RegularChartFamily J N M g)
    (hg : ∀ i, RiemannianMetricComplete (g i)) {K : Set N} (hK : IsCompact K) (hne : K.Nonempty)
    (hcov : K ⊆ ⋃ j, C.model j '' ball 0 (C.inner j)) :
    ∃ (d : ℕ) (f : ∀ i, M i → Coordinates d) (H : N → Coordinates d) (r : Coordinates d → N)
      (O : Set N) (V : Set (Coordinates d)), IsOpen O ∧ K ⊆ O ∧ IsOpen V ∧ MapsTo H O V ∧
      ContMDiff (𝓡 n) (𝓡 d) ∞ H ∧ ContMDiffOn (𝓡 d) (𝓡 n) ∞ r V ∧ EqOn (r ∘ H) id O ∧
      C.HasComparisonJets f H := by
  obtain ⟨U, d, e, r, V, hKU, he, _, _, _, hV, hUV, hr, hleft⟩ :=
    Geometry.exists_contMDiff_embedding_retraction_near_isCompact (I := 𝓡 n) hK hne
  obtain ⟨O, ho, hKO, hcomp⟩ := C.exists_vector_comparison_near_compact hg hK hcov (Coordinates d)
  obtain ⟨f, H, hH, hEq, hj⟩ := hcomp e he
  refine ⟨d, f, H, r, O ∩ U, V, ho.inter U.isOpen, subset_inter hKO hKU, hV, ?_, hH, hr, ?_, hj⟩
  · intro y hy
    rw [hEq hy.1]
    exact hUV ⟨y, hy.2, rfl⟩
  · intro y hy
    exact (congrArg r (hEq hy.1)).trans (hleft y hy.2)

end DifferentialGeometry.HarmonicRadius
