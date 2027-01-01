/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.ForwardChartBounds

/-! # Actual forward coefficient bounds of every finite order -/

noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Analysis.Schauder
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Calculus.Compactness
open scoped Manifold ContDiff BigOperators NNReal
namespace RicciFlow.Geometry.Metric.Family
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- All finite rectangles of actual within-time and spatial coefficient jets
have a common bound on a compact original chart slab, including both time faces.
The constant involves only the original metric and compact chart data. -/
theorem forward_coefficient_jet_bound
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (hg : LocallySmoothOn g (Icc a b)) (p : M)
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hK : IsCompact K)
    (hKU : K ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) (k m : ℕ) :
    let A := fun t y => Matrix.of (fun i j =>
      parabolicChartPrincipalCoefficient g p i j (parabolicPoint t y))
    let drift := fun t y => ∑ i, parabolicChartDriftCoefficient g p i
      (parabolicPoint t y) • EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i
    ∃ C : ℝ≥0, ∀ t ∈ Icc a b, ∀ x ∈ K, ∀ q ≤ k, ∀ r ≤ m,
      (∀ i j, ‖iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun s => A s y i j) (Icc a b) t) x‖ ≤ C) ∧
      ‖iteratedFDeriv ℝ r (fun y => iteratedDerivWithin q
        (fun s => drift s y) (Icc a b) t) x‖ ≤ C := by
  intro A drift
  have hs := forward_chart_coefficients_contDiffOn g hab hg p
  have hU := (isOpen_extChartAt_target (I := I) p).preimage (toEuclidean (E := E)).symm.continuous
  obtain ⟨CA, hCA⟩ := exists_eventual_mixed_jet_rectangle_bound
    (uniqueDiffOn_Icc hab) isCompact_Icc hU hK hKU
    (fun ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) =>
      fun _ t x => A t x ij.1 ij.2) (fun ij t x => A t x ij.1 ij.2)
    (fun ij => hs.1 ij.1 ij.2)
    (fun _ _ _ V hV => Filter.Eventually.of_forall fun _ _ _ => refl_mem_uniformity hV) k m
  obtain ⟨CB, hCB⟩ := exists_eventual_mixed_jet_rectangle_bound
    (uniqueDiffOn_Icc hab) isCompact_Icc hU hK hKU
    (fun _ : Unit => fun _ => drift) (fun _ => drift) (fun _ => hs.2)
    (fun _ _ _ V hV => Filter.Eventually.of_forall fun _ _ _ => refl_mem_uniformity hV) k m
  obtain ⟨n, hAn, hBn⟩ := (hCA.and hCB).exists
  refine ⟨CA + CB, ?_⟩
  intro t ht x hx q hq r hr
  have ha : (CA : ℝ) ≤ (CA + CB : ℝ≥0) := by
    simp only [NNReal.coe_add]
    linarith [CA.coe_nonneg, CB.coe_nonneg]
  have hb : (CB : ℝ) ≤ (CA + CB : ℝ≥0) := by
    simp only [NNReal.coe_add]
    linarith [CA.coe_nonneg, CB.coe_nonneg]
  exact ⟨fun i j => (hAn (i, j) q hq r hr t ht x hx).trans ha,
    (hBn () q hq r hr t ht x hx).trans hb⟩
end RicciFlow.Geometry.Metric.Family
