/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.AnalyticLocalDistance
import RicciFlow.Geometry.Manifold.AnalyticComplementDensity
import RicciFlow.Geometry.Manifold.DenseRestrictionDistance

/-!
# Intrinsic distance is unchanged by removing a proper analytic subset

The local equations give density and arbitrarily sharp local comparisons.
Dense-set path gluing gives the global comparison. Letting the local metric
factor tend to one proves equality for the original restricted metric.
No positive-dimensional hypothesis or global distance estimate is assumed.
-/

open Set Filter Manifold Bundle
open scoped Topology ContDiff ENNReal NNReal

namespace DifferentialGeometry

/-- Removing a locally analytic subset leaves the original intrinsic distance unchanged
on its open complement in a preconnected smooth complex-model manifold. -/
theorem riemannianEDistOf_restrictOpen_eq_of_locally_analytic_complement
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [RegularSpace M] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (O : TopologicalSpace.Opens M) [T2Space O]
    (hlocal : ∀ c : M, ∃ (U : Set E), IsOpen U ∧
      extChartAt 𝓘(ℝ, E) c c ∈ U ∧ U ⊆ (extChartAt 𝓘(ℝ, E) c).target ∧
      ∃ (n : ℕ) (f : Fin n → E → ℂ), (∀ i, AnalyticOnNhd ℂ (f i) U) ∧
        ∀ z ∈ U, (extChartAt 𝓘(ℝ, E) c).symm z ∈ O ↔ ∃ i, f i z ≠ 0)
    (a b : O) :
    riemannianEDistOf (g.restrictOpen O) a b =
      riemannianEDistOf g (a : M) (b : M) := by
  apply le_antisymm _ (riemannianEDistOf_le_restrictOpen g O a b)
  have hdense : Dense (O : Set M) :=
    Manifold.dense_open_of_locally_analytic_complement (E := E) O ⟨a, a.property⟩ hlocal
  have hK (K : ℝ) (hK : 1 < K) :
      riemannianEDistOf (g.restrictOpen O) a b ≤
        ENNReal.ofReal (K * K) * riemannianEDistOf g (a : M) (b : M) := by
    let L : ℝ≥0 := ⟨K * K, mul_self_nonneg K⟩
    have hL : 0 < L := mul_pos (zero_lt_one.trans hK) (zero_lt_one.trans hK)
    have heq : (L : ℝ≥0∞) = ENNReal.ofReal (K * K) :=
      (ENNReal.ofReal_eq_coe_nnreal (mul_self_nonneg K)).symm
    rw [← heq]
    apply riemannianEDistOf_restrictOpen_le_of_dense_local_bound g O hdense L hL _ a b
    intro c
    obtain ⟨U, hU, hc, ht, n, f, hf, hpres⟩ := hlocal c
    obtain ⟨V, hcV, hV⟩ := exists_open_restrictOpen_analytic_distance_comparison
      g c O hU hc ht f hf hpres hK
    exact ⟨V, V.isOpen, hcV, fun x y hx hy ↦ by simpa only [heq] using hV x y hx hy⟩
  by_cases htop : riemannianEDistOf g (a : M) (b : M) = ⊤
  · simp [htop]
  have hlim : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ((1 + ε) * (1 + ε)) *
      riemannianEDistOf g (a : M) (b : M)) (𝓝[>] 0)
      (𝓝 (riemannianEDistOf g (a : M) (b : M))) := by
    have hc : Continuous (fun ε : ℝ ↦ ENNReal.ofReal ((1 + ε) * (1 + ε)) *
        riemannianEDistOf g (a : M) (b : M)) :=
      (ENNReal.continuous_mul_const htop).comp (ENNReal.continuous_ofReal.comp
        ((continuous_const.add continuous_id).mul (continuous_const.add continuous_id)))
    simpa only [add_zero, mul_one, ENNReal.ofReal_one, one_mul] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hlim
  exact eventually_nhdsWithin_of_forall fun ε hε ↦ hK (1 + ε) (lt_add_of_pos_right 1 hε)

end DifferentialGeometry
