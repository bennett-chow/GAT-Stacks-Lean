/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.ChartGeometricLaplacian

/-! Actual local geometric Poisson solutions on relatively compact chart domains. -/
noncomputable section
open MeasureTheory Set Filter Manifold
open scoped ENNReal ContDiff Manifold Topology
namespace DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DeGiorgi DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Genuine existence for Delta_g k=delta on a relatively compact chart domain,
with H01 trace on its smooth coordinate representative. This is local solvability,
not a global annular solution or any assertion of pointwise boundary attainment. -/
theorem exists_local_geometric_poisson
    (hd : 2 ≤ Module.finrank ℝ E) (g : SmoothRiemannianMetric I M) (a : M)
    {Ω : Set V} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩT : closure Ω ⊆ chartTargetEuclid (I := I) a) (δ : ℝ)
    {u₀ : V → ℝ} (hu₀ : MemW1p 2 u₀ Ω) :
    ∃ v : V → ℝ, MemW1p 2 v Ω ∧ MemH01 (fun y => v y - u₀ y) Ω ∧
      ContDiffOn ℝ ∞ v Ω ∧
      ∀ x ∈ (extChartAt I a).source,
        toEuclidean (E := E) (extChartAt I a x) ∈ Ω →
        laplacian (Connection.LeviCivita g) g
          (fun z => v (toEuclidean (E := E) (extChartAt I a z))) x = δ := by
  obtain ⟨v, hv, ht, hs, _, heq⟩ :=
    exists_chart_poisson_dirichlet hd g a hΩ hΩc hΩT δ hu₀
  refine ⟨v, hv, ht, hs, ?_⟩
  intro x hx hxy
  rw [laplacian_chart_comp_eq_flux g a hΩ (subset_closure.trans hΩT) hs hx hxy,
    heq _ hxy]
  exact mul_div_cancel_right₀ δ (densityOnEuclid_pos g a (hΩT (subset_closure hxy))).ne'
end DifferentialGeometry.Analysis.Laplacian.MetricExtension
