/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartIsometry
import RicciFlow.Bamler.MetricFlow.Lemma923MapSliceExamples

/-!
# Non-vacuity of Claim 9.23.6

Examples for `Lemma923ChartIsometry` (Bamler, *Compactness theory of the space of super Ricci
flows*, Inventiones 2023, proof of Lemma 9.23, Claim 9.23.6), with the conclusions used, on the
`0`-dimensional realization `pointRealization` of `Lemma923MapRealizationExamples` and its limit
maps (`pointRealization_exists_limitMap`, `Lemma923MapSliceExamples`).

- `pointRealization_uniform_radii`: the uniform radii U1 and U2 on the compact subwindow
  `[-1/4, 1/4]`, and U3 for the limit maps on `Q` there.
- `pointRealization_isometry_short`: an extension of the limit maps exists
  (`LimitMap.exists_kernelExtension`); it is isometric at short range with one radius on
  `[-1/4, 1/4]`, and at every time of the window it is injective, a topological embedding, and
  preserves the distance of the restricted metric near every point (Definition 9.11(3)).
- `pointRealization_closure_ball`: small balls about the centre stay compactly inside `M'` for
  times near `t(x_∞) = 0`.

In dimension `0` all distances vanish, so these examples show that the hypotheses of the results
are jointly satisfiable; they do not exercise the chart geometry.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

/-- The compact subwindow `[-1/4, 1/4]` lies in the window `(-1/2, 1/2)` of `pointRealization`. -/
theorem pointRealization_Icc_subset :
    Icc (-1 / 4 : ℝ) (1 / 4) ⊆ Ioo pointRealization.lo pointRealization.hi := by
  intro x hx
  change x ∈ Ioo (-1 / 2 : ℝ) (1 / 2)
  constructor <;> linarith [hx.1, hx.2]

/-- **The uniform radii for `pointRealization`** on the compact subwindow `[-1/4, 1/4]`: closed
balls of one radius about `closure M'` lie in one compact set at every time (U1), the time-local
lower comparison holds with one radius (U2), and the limit maps at the times of `Q` there are
isometric at short range with one radius (U3). -/
theorem pointRealization_uniform_radii :
    (∃ R₁ : ℝ, 0 < R₁ ∧ ∃ K₁ : Set pointLimit.domain, IsCompact K₁ ∧
      ∀ w ∈ Icc (-1 / 4 : ℝ) (1 / 4), ∀ p ∈ closure pointRealization.space,
        riemannianClosedBallOf (pointRealization.limitMetric w) p R₁ ⊆ K₁) ∧
    (∃ R₁ : ℝ, 0 < R₁ ∧ ∀ c : ℝ, 0 < c → c < 1 → ∀ w ∈ Icc (-1 / 4 : ℝ) (1 / 4), ∀ᶠ σ in 𝓝 w,
      ∀ p ∈ closure pointRealization.space, ∀ q : pointLimit.domain,
        riemannianEDistOf (pointRealization.limitMetric σ) p q < ENNReal.ofReal (c * R₁) →
          ENNReal.ofReal c * riemannianEDistOf (pointRealization.limitMetric w) p q ≤
            riemannianEDistOf (pointRealization.limitMetric σ) p q) ∧
    ∃ Φ : LimitMap pointRealization, ∃ δ : ℝ, 0 < δ ∧
      ∀ w (hw : w ∈ Φ.Q), w ∈ Icc (-1 / 4 : ℝ) (1 / 4) → ∀ p q : pointRealization.space,
        edist (Φ.map w hw p) (Φ.map w hw q) < ENNReal.ofReal δ →
          edist (Φ.map w hw p) (Φ.map w hw q) =
            riemannianEDistOf (pointRealization.limitMetric w) (p : pointLimit.domain) q := by
  obtain ⟨Φ, -⟩ := pointRealization_exists_limitMap
  exact ⟨pointRealization.exists_uniform_closedBall pointRealization_Icc_subset,
    pointRealization.exists_uniform_limitMetric_lower pointRealization_Icc_subset, Φ,
    Φ.exists_isometry_short_uniform pointRealization_Icc_subset⟩

/-- **Claim 9.23.6 for `pointRealization`**: there are limit maps and an extension of them to the
whole window; the extended maps are isometric at short range with one radius on `[-1/4, 1/4]`,
and at every time of the window the extended map is injective, a topological embedding, and
preserves the distance of the metric restricted to `M'` near every point (Definition 9.11(3)). -/
theorem pointRealization_isometry_short :
    ∃ Φ : LimitMap pointRealization, ∃ Cs : ℝ, ∃ X : KernelExtension Φ Cs,
      (∃ δ : ℝ, 0 < δ ∧ ∀ w (hw : w ∈ Ioo pointRealization.lo pointRealization.hi),
        w ∈ Icc (-1 / 4 : ℝ) (1 / 4) → ∀ p q : pointRealization.space,
          edist (X.map w hw p) (X.map w hw q) < ENNReal.ofReal δ →
            edist (X.map w hw p) (X.map w hw q) =
              riemannianEDistOf (pointRealization.limitMetric w) (p : pointLimit.domain) q) ∧
      ∀ w (hw : w ∈ Ioo pointRealization.lo pointRealization.hi),
        Function.Injective (X.map w hw) ∧ Topology.IsEmbedding (X.map w hw) ∧
          ∀ p : pointRealization.spaceOpens, ∃ U ∈ 𝓝 p, ∀ a ∈ U, ∀ b ∈ U,
            edist (X.map w hw ⟨a.1, a.2⟩) (X.map w hw ⟨b.1, b.2⟩) =
              riemannianEDistOf ((pointRealization.limitMetric w).restrictOpen
                pointRealization.spaceOpens) a b := by
  obtain ⟨Φ, -⟩ := pointRealization_exists_limitMap
  obtain ⟨Cs, -, ⟨X⟩⟩ := Φ.exists_kernelExtension
  exact ⟨Φ, Cs, X, X.exists_isometry_short pointRealization_Icc_subset, fun w hw =>
    ⟨X.injective_map hw, X.isEmbedding_map hw, X.exists_mem_nhds_edist_eq hw⟩⟩

/-- **Small balls about the centre of `pointRealization` stay compactly inside `M'`** for times
near `t(x_∞) = 0`. -/
theorem pointRealization_closure_ball :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ᶠ σ in 𝓝 (basePoint.time : ℝ), ∀ ρ ≤ r₀,
      IsCompact (closure (riemannianBallOf (pointRealization.limitMetric σ)
        ⟨pointLimit.center, pointLimit.center_mem⟩ ρ)) ∧
      closure (riemannianBallOf (pointRealization.limitMetric σ)
        ⟨pointLimit.center, pointLimit.center_mem⟩ ρ) ⊆ pointRealization.space :=
  pointRealization.exists_closure_riemannianBallOf_subset_nhds pointRealization.time_mem
    pointRealization.center_mem_space

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

end
