/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.DerivativeNormSum
import DifferentialGeometry.Geometry.Curvature.PositiveStability

/-! # All-plane sectional positivity from source covariant metric norms

The reference is an actual metric on the finite-dimensional model space.
The compact reference set determines a threshold before every open comparison
carrier and candidate. The geometric perturbation engine is the pinned
`exists_pos_sectionalCurvature_of_small_metricDerivENormSupOn`.
-/

noncomputable section
open Set DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The sum of reference-covariant derivative suprema through any order at least
two preserves sectional positivity on every independent pair. One threshold
works for all open candidate carriers; the reference metric is fixed on `E`. -/
theorem exists_pos_sectionalCurvature_of_small_covariant_sum
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) {K : Set E} (hK : IsCompact K)
    (hpos : ∀ x ∈ K, ∀ u v : TangentSpace 𝓘(ℝ, E) x,
      LinearIndependent ℝ ![u, v] → 0 < sectionalCurvature G x u v) :
    ∃ δ > 0, ∀ (O : TopologicalSpace.Opens E)
      (g : SmoothRiemannianMetric 𝓘(ℝ, E) O) (p : ℕ), 2 ≤ p →
      metricDerivENormSumOn {x : O | (x : E) ∈ K} p
        g (G.restrictOpen O) (G.restrictOpen O) < ENNReal.ofReal δ →
      ∀ x : O, (x : E) ∈ K → ∀ u v : TangentSpace 𝓘(ℝ, E) x,
        LinearIndependent ℝ ![u, v] → 0 < sectionalCurvature g x u v := by
  obtain ⟨δ, hδ, ht⟩ := exists_pos_sectionalCurvature_of_small_metricDerivENormSupOn G hK
    (fun x hx u v hne => hpos x hx u v
      (linearIndependent_pair_of_sectionalCurvatureDenominator_pos G x u v
        ((sectionalCurvatureDenominator_nonneg G x u v).lt_of_ne' hne)))
  refine ⟨δ, hδ, fun O g p hp hs x hx u v huv => ?_⟩
  have hb := (metricDerivENormSupOn_mono (K := {x : O | (x : E) ∈ K})
    Subset.rfl hp g (G.restrictOpen O) (G.restrictOpen O)).trans
    (metricDerivENormSupOn_le_sum _ p g (G.restrictOpen O) (G.restrictOpen O))
  exact ht O g (hb.trans_lt hs) x hx u v
    (ne_of_gt (sectionalCurvatureDenominator_pos_of_linearIndependent g x u v huv))

/-- A uniformly small pointwise covariant two-jet sum also preserves all-plane
positivity. The half-margin in the proof makes the global supremum strict. -/
theorem exists_pos_sectionalCurvature_of_small_pointwise_covariant_sum
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E) {K : Set E} (hK : IsCompact K)
    (hpos : ∀ x ∈ K, ∀ u v : TangentSpace 𝓘(ℝ, E) x,
      LinearIndependent ℝ ![u, v] → 0 < sectionalCurvature G x u v) :
    ∃ δ > 0, ∀ (O : TopologicalSpace.Opens E)
      (g : SmoothRiemannianMetric 𝓘(ℝ, E) O),
      (∀ x : O, (x : E) ∈ K →
        (∑ j ∈ Finset.range 3, metricDerivNorm j g (G.restrictOpen O)
          (G.restrictOpen O) x) < δ) →
      ∀ x : O, (x : E) ∈ K → ∀ u v : TangentSpace 𝓘(ℝ, E) x,
        LinearIndependent ℝ ![u, v] → 0 < sectionalCurvature g x u v := by
  obtain ⟨ε, hε, ht⟩ := exists_pos_sectionalCurvature_of_small_metricDerivENormSupOn G hK
    (fun x hx u v hne => hpos x hx u v
      (linearIndependent_pair_of_sectionalCurvatureDenominator_pos G x u v
        ((sectionalCurvatureDenominator_nonneg G x u v).lt_of_ne' hne)))
  refine ⟨ε / 2, half_pos hε, fun O g hs x hx u v huv => ?_⟩
  have hb := metricDerivENormSupOn_le_of_pointwise_sum_le
    {x : O | (x : E) ∈ K} 2 g (G.restrictOpen O) (G.restrictOpen O)
    (ε / 2) (fun x hx => (hs x hx).le)
  have hlt : ENNReal.ofReal (ε / 2) < ENNReal.ofReal ε :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (half_pos hε).le).mpr (half_lt_self hε)
  exact ht O g (hb.trans_lt hlt) x hx u v
    (ne_of_gt (sectionalCurvatureDenominator_pos_of_linearIndependent g x u v huv))

end DifferentialGeometry.Geometry.Curvature
