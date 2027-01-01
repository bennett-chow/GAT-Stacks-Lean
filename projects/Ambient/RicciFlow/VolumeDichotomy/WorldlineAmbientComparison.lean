/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineCompactMetricComparison
import DifferentialGeometry.Geometry.Metric.Restriction

/-! # Compact whole-slice balls in the genuine open flow carrier -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry TopologicalSpace
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Uniform two-sided comparison on a compact full-slice set transported in an
actual open-carrier Ricci flow. No curvature bound on the whole slice is used. -/
theorem worldline_eventually_ambient_metric_comparison
    (g₀ : SmoothRiemannianMetric I M) (U : Opens M)
    {g : ℝ → SmoothRiemannianMetric I U} {T : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g T) {a b t₀ C : ℝ}
    (hT : Icc a b ⊆ T) (ha : a < t₀) (hb : t₀ < b)
    (hzero : g t₀ = g₀.restrictOpen U) {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U)
    (hC : 1 < C) :
    ∀ᶠ t in 𝓝 t₀, ∀ z : U, (z : M) ∈ K → ∀ v : TangentSpace I z,
      g₀.inner z v v ≤ C ^ 2 * (g t).inner z v v ∧
      (g t).inner z v v ≤ C ^ 2 * g₀.inner z v v := by
  have hKlift : IsCompact ((Subtype.val : U → M) ⁻¹' K) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK (by
      intro z hz
      exact ⟨⟨z, hKU hz⟩, rfl⟩)
  have hCsq : 1 < C ^ 2 := by nlinarith
  have hpos : 0 < C ^ 2 := zero_lt_one.trans hCsq
  have hinv : (C ^ 2)⁻¹ < 1 := (inv_lt_one₀ hpos).mpr hCsq
  filter_upwards [worldline_eventually_metric_comparison_on_compact hg hT ha hb
    hKlift hinv hCsq] with t ht z hz v
  have hh := ht z hz v
  rw [hzero] at hh
  change (C ^ 2)⁻¹ * g₀.inner z v v ≤ (g t).inner z v v ∧
    (g t).inner z v v ≤ C ^ 2 * g₀.inner z v v at hh
  exact ⟨(inv_mul_le_iff₀ hpos).mp hh.1, hh.2⟩

end RicciFlow.VolumeDichotomy
