/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.AdjointChartCoefficients
import RicciFlow.Analysis.Parabolic.LocalCylinder.CoefficientFirstBounds
import DifferentialGeometry.Analysis.Schauder.Elliptic.CompactEllipticity

/-! # Compact bounds for the actual reflected adjoint coefficients -/

noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Schauder
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Geometry.Metric.Family
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Actual reflected inverse metric coefficients have one strictly positive
ellipticity constant on a compact chart slab, including its time faces. -/
theorem reflected_chart_uniform_ellipticity
    (g : ℝ → SmoothRiemannianMetric I M) {a b c d : ℝ} (hab : a < b)
    (hg : LocallySmoothOn g (Icc a b)) (had : a ≤ -d) (hcb : -c ≤ b) (p : M)
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hK : IsCompact K)
    (hKU : K ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) :
    (∀ t ∈ Icc c d, ∀ y ∈ K, (Matrix.of (fun i j =>
      parabolicChartPrincipalCoefficient (fun r => g (-r)) p i j
        (parabolicPoint t y))).IsHermitian) ∧
    ∃ ell : ℝ, 0 < ell ∧ ∀ t ∈ Icc c d, ∀ y ∈ K,
      ∀ z : Fin (Module.finrank ℝ E) → ℝ,
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j,
        parabolicChartPrincipalCoefficient (fun r => g (-r)) p i j
          (parabolicPoint t y) * z i * z j := by
  let A := fun q : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
    Matrix.of (fun i j => parabolicChartPrincipalCoefficient (fun r => g (-r)) p i j
      (parabolicPoint q.1 q.2))
  have hp (q) (hq : q ∈ Icc c d ×ˢ K) : (A q).PosDef := by
    simpa only [A, parabolicChartPrincipalCoefficient, euclideanChartPoint,
      parabolicPoint_time, parabolicPoint_space, chartInvGramOnE] using
      chartInvGramOnE_posDef (g (-q.1)) p (hKU hq.2)
  have hs := (reflected_adjoint_chart_coefficients_contDiffOn g hab hg had hcb p).1
  obtain ⟨ell, hell, hb⟩ := exists_uniform_matrix_quadratic_lower_bound
    (isCompact_Icc.prod hK) A
    (fun i j => ((hs i j).continuousOn.mono (prod_mono Subset.rfl hKU))) hp
  refine ⟨fun t ht y hy => (hp (t, y) ⟨ht, hy⟩).isHermitian, ell, hell, ?_⟩
  intro t ht y hy z
  have hh := hb (t, y) ⟨ht, hy⟩ (WithLp.toLp 2 z)
  simpa only [A, Matrix.of_apply, EuclideanSpace.real_norm_sq_eq, WithLp.toLp_ofLp,
    dotProduct, Matrix.mulVec, Finset.mul_sum, ← mul_assoc, Pi.star_apply, star_trivial,
    mul_comm (z _) (parabolicChartPrincipalCoefficient _ _ _ _ _)] using hh

/-- The original metric alone supplies all six first coefficient bounds needed
by the slice-mass estimate, uniformly on a compact reflected chart slab. -/
theorem reflected_adjoint_first_coefficient_bound
    (g : ℝ → SmoothRiemannianMetric I M) {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hg : LocallySmoothOn g (Icc a b)) (had : a ≤ -d) (hcb : -c ≤ b) (p : M)
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hK : IsCompact K)
    (hKU : K ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) :
    let A := fun t y => Matrix.of (fun i j =>
      parabolicChartPrincipalCoefficient (fun r => g (-r)) p i j (parabolicPoint t y))
    let drift := fun t y => ∑ i, parabolicChartDriftCoefficient (fun r => g (-r)) p i
      (parabolicPoint t y) • EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i
    let potential := fun t y => parabolicChartPotentialCoefficient (I := I)
      (fun r x => volumeRateWithin g a b (-r) x) p (parabolicPoint t y)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc c d, ∀ x ∈ K,
      (∀ i j, |A t x i j| ≤ C) ∧ ‖drift t x‖ ≤ C ∧
      (∀ i j, ‖fderiv ℝ (fun y => A t y i j) x‖ ≤ C) ∧
      ‖fderiv ℝ (drift t) x‖ ≤ C ∧ ‖fderiv ℝ (potential t) x‖ ≤ C ∧
      |potential t x| ≤ C := by
  intro A drift potential
  have hs := reflected_adjoint_chart_coefficients_contDiffOn g hab hg had hcb p
  obtain ⟨C, hC, hb⟩ :=
    RicciFlow.Analysis.Parabolic.LocalCylinder.exists_eventual_first_coefficient_bound
      (uniqueDiffOn_Icc hcd) isCompact_Icc
      ((isOpen_extChartAt_target p).preimage (toEuclidean (E := E)).symm.continuous)
      hK hKU (fun _ => A) A (fun _ => drift) drift (fun _ => potential) potential
      hs.1 hs.2.1 hs.2.2
      (fun _ _ _ _ V hV => Filter.Eventually.of_forall fun _ _ _ => refl_mem_uniformity hV)
      (fun _ _ V hV => Filter.Eventually.of_forall fun _ _ _ => refl_mem_uniformity hV)
      (fun _ _ V hV => Filter.Eventually.of_forall fun _ _ _ => refl_mem_uniformity hV)
  obtain ⟨n, hn⟩ := hb.exists
  exact ⟨C, hC, hn⟩
end RicciFlow.Geometry.Metric.Family
