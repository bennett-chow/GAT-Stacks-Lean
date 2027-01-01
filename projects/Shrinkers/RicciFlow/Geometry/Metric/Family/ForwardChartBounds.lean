/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.ForwardChartCoefficients
import RicciFlow.Analysis.Calculus.Compactness.MixedJetUniformBounds
import DifferentialGeometry.Analysis.Schauder.Elliptic.CompactEllipticity

/-! # Compact bounds for the actual forward coefficients -/

noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Schauder
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Geometry.Metric.Family
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Actual forward inverse metric coefficients have one strictly positive
ellipticity constant on a compact chart slab, including its time faces. -/
theorem forward_chart_uniform_ellipticity
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (hg : LocallySmoothOn g (Icc a b)) (p : M)
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hK : IsCompact K)
    (hKU : K ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) :
    (∀ t ∈ Icc a b, ∀ y ∈ K, (Matrix.of (fun i j =>
      parabolicChartPrincipalCoefficient g p i j
        (parabolicPoint t y))).IsHermitian) ∧
    ∃ ell : ℝ, 0 < ell ∧ ∀ t ∈ Icc a b, ∀ y ∈ K,
      ∀ z : Fin (Module.finrank ℝ E) → ℝ,
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j,
        parabolicChartPrincipalCoefficient g p i j
          (parabolicPoint t y) * z i * z j := by
  let A := fun q : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
    Matrix.of (fun i j => parabolicChartPrincipalCoefficient g p i j
      (parabolicPoint q.1 q.2))
  have hp (q) (hq : q ∈ Icc a b ×ˢ K) : (A q).PosDef := by
    simpa only [A, parabolicChartPrincipalCoefficient, euclideanChartPoint,
      parabolicPoint_time, parabolicPoint_space, chartInvGramOnE] using
      chartInvGramOnE_posDef (g q.1) p (hKU hq.2)
  have hs := (forward_chart_coefficients_contDiffOn g hab hg p).1
  obtain ⟨ell, hell, hb⟩ := exists_uniform_matrix_quadratic_lower_bound
    (isCompact_Icc.prod hK) A
    (fun i j => ((hs i j).continuousOn.mono (prod_mono Subset.rfl hKU))) hp
  refine ⟨fun t ht y hy => (hp (t, y) ⟨ht, hy⟩).isHermitian, ell, hell, ?_⟩
  intro t ht y hy z
  have hh := hb (t, y) ⟨ht, hy⟩ (WithLp.toLp 2 z)
  simpa only [A, Matrix.of_apply, EuclideanSpace.real_norm_sq_eq, WithLp.toLp_ofLp,
    dotProduct, Matrix.mulVec, Finset.mul_sum, ← mul_assoc, Pi.star_apply, star_trivial,
    mul_comm (z _) (parabolicChartPrincipalCoefficient _ _ _ _ _)] using hh

end RicciFlow.Geometry.Metric.Family
