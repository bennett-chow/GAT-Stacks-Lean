/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.CompactMetricProducer
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityFamily

/-! SOURCE candidates for the actual positive volume-density constants. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff Manifold Topology
namespace Pro.MovingMass
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}

/-- The actual evolving density and reciprocal are bounded on the original compact
cylinder. No bound on the total spatial volume is assumed or needed. -/
theorem compact_density_bounds_source
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (h : SmoothRiemannianMetric I M) {T : Set ℝ} (hT : IsCompact T)
    (hreg : T ⊆ D.regular) {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ T, ∀ x ∈ K,
      C⁻¹ ≤ density h (S.base.metric t) x ∧ density h (S.base.metric t) x ≤ C := by
  have hρ := (riemannianVolumeDensity_contMDiffOn_of_metricFamilySmoothOn
    hS.smoothMetric h).continuousOn
  have hσ := (riemannianVolumeDensity_swap_contMDiffOn_of_metricFamilySmoothOn
    hS.smoothMetric h).continuousOn
  have hTK : T ×ˢ K ⊆ D.regular ×ˢ (univ : Set M) :=
    prod_mono hreg (subset_univ K)
  obtain ⟨R,hR⟩ := (hT.prod hK).exists_bound_of_continuousOn (hρ.mono hTK)
  obtain ⟨Ri,hRi⟩ := (hT.prod hK).exists_bound_of_continuousOn (hσ.mono hTK)
  let C := max 1 (max R Ri)
  have hC : 1 ≤ C := le_max_left _ _
  have hCp : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨C,hC,?_⟩
  intro t ht x hx
  have huR : |density h (S.base.metric t) x| ≤ R := by
    simpa only [Real.norm_eq_abs, SolutionOn.family_metric, density] using hR (t, x) ⟨ht, hx⟩
  have hiR : |density (S.base.metric t) h x| ≤ Ri := by
    simpa only [Real.norm_eq_abs, SolutionOn.family_metric, density] using hRi (t, x) ⟨ht, hx⟩
  have hu : density h (S.base.metric t) x ≤ C :=
    (le_abs_self _).trans (huR.trans ((le_max_left R Ri).trans (le_max_right 1 _)))
  have hi : density (S.base.metric t) h x ≤ C :=
    (le_abs_self _).trans (hiR.trans ((le_max_right R Ri).trans (le_max_right 1 _)))
  have hp := density_positive h (S.base.metric t) x
  have hi' : (density h (S.base.metric t) x)⁻¹ ≤ C := by
    have he := eq_inv_of_mul_eq_one_right (density_reciprocal h (S.base.metric t) x)
    rwa [he] at hi
  have hlo : C⁻¹ ≤ density h (S.base.metric t) x := by
    rw [inv_eq_one_div,div_le_iff₀ hCp]
    simpa only [mul_comm] using (div_le_iff₀ hp).mp
      (show 1 / density h (S.base.metric t) x ≤ C by simpa only [one_div] using hi')
  exact ⟨hlo,hu⟩
end Pro.MovingMass
