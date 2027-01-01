/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.FiniteSums
import DifferentialGeometry.Topology.Manifold.Embedding.CompactRetraction

/-! Smooth approximation of fixed target functions and Whitney embeddings on a compact cover. -/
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
local notation "E" => Coordinates n

/-- All smooth real target tests can be approximated simultaneously in the finitely many
observation charts. A single neighborhood of the compact set works for every target test. -/
theorem RegularChartFamily.exists_scalar_comparison_near_compact (C : RegularChartFamily J N M g)
    (hg : ∀ i, RiemannianMetricComplete (g i)) {K : Set N} (hK : IsCompact K)
    (hcov : K ⊆ ⋃ j, C.model j '' ball 0 (C.inner j)) :
    ∃ O : Set N, IsOpen O ∧ K ⊆ O ∧ ∀ F : N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ F →
      ∃ (f : ∀ i, M i → ℝ) (H : N → ℝ), ContMDiff (𝓡 n) 𝓘(ℝ) ∞ H ∧ EqOn H F O ∧
        C.HasComparisonJets f H := by
  let := Fintype.ofFinite J
  have hV j : IsOpen (C.model j '' ball 0 (C.inner j)) :=
    (C.model j).isOpen_image_of_subset_source isOpen_ball
      (C.source_eq j ▸ ball_subset_ball ((C.inner_lt j).trans (C.middle_lt j)).le)
  obtain ⟨O, ho, hKO, hpart⟩ := exists_smooth_scalar_decomposition (n := n) hK _ hV hcov
  refine ⟨O, ho, hKO, fun F hF => ?_⟩
  obtain ⟨b, hb, hs, he⟩ := hpart F hF
  choose a h using fun j => C.exists_comparisonJets_of_supported hg j (hb j)
    ((subset_tsupport _).trans (hs j))
  exact ⟨_, _, ContMDiff.sum (fun j _ => hb j), he,
    RegularChartFamily.HasComparisonJets.finset_sum Finset.univ h hb⟩

/-- On the same neighborhood one can approximate a map into any finite-dimensional real
normed space, in values and first derivatives. -/
theorem RegularChartFamily.exists_vector_comparison_near_compact (C : RegularChartFamily J N M g)
    (hg : ∀ i, RiemannianMetricComplete (g i)) {K : Set N} (hK : IsCompact K)
    (hcov : K ⊆ ⋃ j, C.model j '' ball 0 (C.inner j))
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ O : Set N, IsOpen O ∧ K ⊆ O ∧ ∀ F : N → V, ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ F →
      ∃ (f : ∀ i, M i → V) (H : N → V), ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ H ∧ EqOn H F O ∧
        C.HasComparisonJets f H := by
  obtain ⟨O, ho, hKO, happ⟩ := C.exists_scalar_comparison_near_compact hg hK hcov
  refine ⟨O, ho, hKO, fun F hF => ?_⟩
  let b := Module.finBasis ℝ V
  let A j := (b.coord j).toContinuousLinearMap
  let B j := (ContinuousLinearMap.id ℝ ℝ).smulRight (b j)
  choose f H hs he hj using fun j => happ (A j ∘ F) ((A j).contMDiff.comp hF)
  have hsm j := (B j).contMDiff.comp (hs j)
  refine ⟨_, _, ContMDiff.sum (fun j _ => hsm j), fun y hy => ?_,
    RegularChartFamily.HasComparisonJets.finset_sum Finset.univ
      (fun j => (hj j).clm (hs j) (B j)) hsm⟩
  change ∑ j, H j y • b j = F y
  simp_rw [fun j => he j hy]
  exact b.sum_repr (F y)

end DifferentialGeometry.HarmonicRadius
