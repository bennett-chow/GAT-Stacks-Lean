/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.EntropyRegularityScaling
import RicciFlow.Bamler.Regularity.LowDimensionalRadius
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Entropy regularity in the canonical dimensional model

For each dimension, choose the standard Euclidean model before
choosing the regularity constant. That constant precedes every compact
connected source manifold, original flow, kernel, pole, time and radius.

This is the canonical-model form of Bamler I Theorem 10.2,
arXiv:2008.07093v3. An arbitrary existing atlas is not silently changed.
The separate `LowDimensionalRadius` module handles actual dimension at
most one without any entropy or heat-kernel premise.
-/

set_option autoImplicit false
noncomputable section

open Set Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal

universe u

namespace RicciFlow.Bamler.Regularity

/-- A dimensional constant controls the original two-sided curvature
radius for every actual compact connected source in the canonical
Euclidean model. Its original entropy reference is exactly `t - r²`.
The constant is chosen before the manifold, its structures, flow, kernel,
arbitrary spatial pole, time and positive physical radius. -/
theorem exists_canonical_entropy_regularity_scale (n : ℕ) (hn : 0 < n) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
        [T2Space M] [CompactSpace M] [ConnectedSpace M]
        (D : RealTimeInterval)
        (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M) D),
        OrdConnected D.carrier →
        interior D.carrier ⊆ D.regular →
        RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier →
        ∀ K : KernelFunction M,
          IsEvolvingHeatKernelOn S.base.metric D.carrier K →
          ∀ (x : M) (t r : ℝ), 0 < r →
            Icc (t - r ^ 2) t ⊆ D.carrier →
            -ε ≤ pointedNashEntropy S.base.metric K (t - r ^ 2) t x →
            ENNReal.ofReal (ε * r) ≤ curvatureRadius S x t := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by simpa only [finrank_euclideanSpace_fin] using hn.ne'⟩
  obtain ⟨ε, hε, hbound⟩ := exists_entropy_regularity_scale.{u, 0, 0}
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
  refine ⟨min ε 1, lt_min hε (by norm_num), min_le_right _ _, ?_⟩
  intro M _ _ _ _ _ _ D S hinterval hregular hflow K hK x t r hr hwindow hN
  have htime : t - r ^ 2 < t := by nlinarith [sq_pos_of_pos hr]
  have hS : IsSolutionOn S :=
    hflow.isSolutionOn_of_ordConnected hinterval htime hwindow
  let F : PointedFlowData.{u, 0, 0} 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) D :=
    { M := M
      basepoint := x
      S := S
      isSolution := hS }
  let : CompactSpace F.M := inferInstanceAs (CompactSpace M)
  let : ConnectedSpace F.M := inferInstanceAs (ConnectedSpace M)
  have hNε : -ε ≤ pointedNashEntropy S.base.metric K (t - r ^ 2) t x :=
    (neg_le_neg (min_le_left ε 1)).trans hN
  have hraw : ENNReal.ofReal (ε * r) ≤ curvatureRadius S x t :=
    hbound D F hinterval hregular hflow K hK t r hr hwindow x hNε
  exact (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (min_le_left ε 1) hr.le)).trans hraw

/-- The same canonical-dimensional curvature implication holds for every
natural dimension with a supplied actual original kernel. In dimension
zero its conclusion follows from infinite curvature radius; this does not
assert a new zero-dimensional canonical-kernel construction. -/
theorem exists_canonical_entropy_regularity_scale_all_dimensions (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
        [T2Space M] [CompactSpace M] [ConnectedSpace M]
        (D : RealTimeInterval)
        (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M) D),
        OrdConnected D.carrier →
        interior D.carrier ⊆ D.regular →
        RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier →
        ∀ K : KernelFunction M,
          IsEvolvingHeatKernelOn S.base.metric D.carrier K →
          ∀ (x : M) (t r : ℝ), 0 < r →
            Icc (t - r ^ 2) t ⊆ D.carrier →
            -ε ≤ pointedNashEntropy S.base.metric K (t - r ^ 2) t x →
            ENNReal.ofReal (ε * r) ≤ curvatureRadius S x t := by
  by_cases hn : 0 < n
  · exact exists_canonical_entropy_regularity_scale n hn
  · have hnzero : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    refine ⟨1, by norm_num, le_rfl, ?_⟩
    intro M _ _ _ _ _ _ D S _ _ _ _ _ x t r _ _ _
    rw [curvatureRadius_eq_top_of_finrank_le_one S (by simp) x t]
    exact le_top

end RicciFlow.Bamler.Regularity
