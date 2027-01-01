/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.CanonicalStrongSplittingRegularity
import RicciFlow.Bamler.Structure.WeakSplittingDimensionBound

/-! # The canonical-dimensional splitting regularity assumption

Bamler III, arXiv:2009.03243v2, `Aspt_working_ass` and the following
unnumbered lemma for Delta=1. The signed splitting indices and BOTH alternatives
are retained. The original full kernel, flow and two-sided curvature radius are
used. The canonical model is chosen before the dimension/entropy constant.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Regularity
open scoped Manifold ContDiff ENNReal
universe u
namespace RicciFlow.Bamler.Structure

/-- The working splitting regularity condition at a fixed dimension and
codimension parameter, in the canonical Euclidean model. For each entropy bound
one positive tolerance is chosen before all original geometric data. -/
def CanonicalSplittingRegularity (n Δ : ℕ) : Prop :=
  ∀ Y : ℝ, ∃ ε : ℝ, ε ∈ Ioo (0 : ℝ) 1 ∧
    ∀ (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [T2Space M] [CompactSpace M]
      (D : RealTimeInterval)
      (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M) D),
      OrdConnected D.carrier → interior D.carrier ⊆ D.regular →
      RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier →
      ∀ K : KernelFunction M, IsEvolvingHeatKernelOn S.base.metric D.carrier K →
      ∀ (p : M) (T r : ℝ), 0 < r →
        Icc (splittingStart T ε r) T ⊆ D.carrier →
        -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p →
        (IsStronglySplit S.base.metric K T ε r p ((n : ℤ) + 3 - Δ) ∨
          (IsAlmostStatic S K T ε r p ∧
            IsStronglySplit S.base.metric K T ε r p ((n : ℤ) + 1 - Δ))) →
        ENNReal.ofReal (ε * r) ≤ curvatureRadius S p T

/-- The preliminary curvature theorem proves the working assumption for Delta=1.
The excessive-dimensional first alternative is excluded by the actual kernel and
weak-splitting dimension bound; it is not dropped from the public condition. -/
theorem canonicalSplittingRegularity_one (n : ℕ) : CanonicalSplittingRegularity.{u} n 1 := by
  intro Y
  obtain ⟨σ, hσ, _, hh⟩ := exists_canonical_strongSplitting_curvature_scale.{u} n Y
  let ε := min σ (weakSplittingDimensionThreshold n)
  have he : ε ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hσ (weakSplittingDimensionThreshold_spec n).1,
      (min_le_right _ _).trans_lt (weakSplittingDimensionThreshold_spec n).2⟩
  refine ⟨ε, he, ?_⟩
  intro M _ _ _ _ _ D S hi hreg hflow K hK p T r hr hwindow hN halt
  rcases halt with hstrong | ⟨hstatic, hstrong⟩
  · have hat : splittingStart T ε r < T :=
      (splitting_time_order he.1 he.2 hr).1.trans (splitting_time_order he.1 he.2 hr).2
    have hKslab := hK (splittingStart T ε r) T hat hwindow
    have hg : MetricFamilyLocallySmoothOn S.base.metric (splittingStart T ε r) T :=
      metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hwindow
    have hbound := (hstrong.isWeaklySplit he.1 he.2 hr).dimension_le_of_small_epsilon
      hKslab hg le_rfl le_rfl he.1 hr
      (by simpa only [finrank_euclideanSpace_fin] using
        (min_le_right σ (weakSplittingDimensionThreshold n)))
    simp only [finrank_euclideanSpace_fin, Nat.cast_one] at hbound
    omega
  · apply hh M D S hi hreg hflow K hK p T ε r hstatic
    · simpa only [Nat.cast_one, add_sub_cancel_right] using hstrong
    · exact min_le_left _ _
    · exact hN

end RicciFlow.Bamler.Structure
