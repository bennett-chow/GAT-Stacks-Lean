import IndexTheory.Integration.MetricVolumeForm

/-! # Naturality of oriented metric volume under fiber isometries -/

open Bundle Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- A linear isometry of the actual tangent metrics preserves the canonical
volume form when it carries the chosen orientation to the chosen orientation. -/
theorem metricVolumeFormAt_map {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (h : DifferentialGeometry.SmoothRiemannianMetric J N)
    (oM : DifferentialGeometry.ManifoldOrientation I M n)
    (oN : DifferentialGeometry.ManifoldOrientation J N n) (x : M) (y : N)
    (L : TangentSpace I x ≃L[ℝ] TangentSpace J y)
    (hL : ∀ v w, h.inner y (L v) (L w) = g.inner x v w)
    (ho : Orientation.map (Fin n) L.toLinearEquiv (oM.orientation x) = oN.orientation y) :
    (metricVolumeFormAt h oN y).compContinuousLinearMap L.toContinuousLinearMap =
      metricVolumeFormAt g oM x := by
  have hn : 0 < n := oM.dimension_eq ▸ Module.finrank_pos (R := ℝ) (M := E)
  obtain ⟨b, hb, hbo⟩ := exists_pos_metricOrthonormalBasis g oM x hn
  let c := b.map L.toLinearEquiv
  have hc : ∀ i j, h.inner y (c i) (c j) = if i = j then 1 else 0 := by
    intro i j
    exact (hL (b i) (b j)).trans (hb i j)
  have hco : c.orientation = oN.orientation y := by
    rw [Basis.orientation_map, hbo]
    exact ho
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [((metricVolumeFormAt h oN y).compContinuousLinearMap
      L.toContinuousLinearMap).toAlternatingMap.eq_smul_basis_det b,
    (metricVolumeFormAt g oM x).toAlternatingMap.eq_smul_basis_det b]
  congr 1
  change metricVolumeFormAt h oN y c = metricVolumeFormAt g oM x b
  rw [metricVolumeFormAt_apply_basis h oN y c hc hco,
    metricVolumeFormAt_apply_basis g oM x b hb hbo]

end IndexTheory
