/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.AdjointChartBounds
import RicciFlow.Geometry.Metric.Family.AdjointChartDensity
import RicciFlow.Analysis.Parabolic.LocalCylinder.UniformFamilySliceMass

/-! # One original geometric bound for all normalized adjoint solutions -/

noncomputable section
open Set Metric Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Analysis.Schauder DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Metric.Family
open RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped Manifold ContDiff NNReal ENNReal BigOperators
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The original metric and compact chart cylinder determine a single scalar
bound for every nonnegative smooth solution of the actual reflected adjoint
chart equation with actual weighted slice mass at most one. The bound is chosen
before the solution. Both original time endpoints are allowed. -/
theorem exists_uniform_adjoint_chart_scalar_bound
    (g : ℝ → SmoothRiemannianMetric I M) {a b c c₁ d R r : ℝ}
    (hn : 0 < Module.finrank ℝ E) (hab : a < b)
    (hg : LocallySmoothOn g (Icc a b)) (had : a ≤ -d) (hcb : -c ≤ b)
    (hR : 0 < R) (hR1 : R ≤ 1) (hcc : c < c₁) (hcd : c₁ < d) (hrR : r < R)
    (p : M) (x₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (hball : closedBall x₀ R ⊆
      (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) :
    let A := fun t y => Matrix.of (fun i j =>
      parabolicChartPrincipalCoefficient (fun s => g (-s)) p i j (parabolicPoint t y))
    let drift := fun t y => ∑ i, parabolicChartDriftCoefficient (fun s => g (-s)) p i
      (parabolicPoint t y) • EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i
    let potential := fun t y => parabolicChartPotentialCoefficient (I := I)
      (fun s x => volumeRateWithin g a b (-s) x) p (parabolicPoint t y)
    ∃ B : ℝ≥0, ∀ u : ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ,
      ContDiffOn ℝ ∞ (Function.uncurry u)
        (Icc c d ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) →
      (∀ t ∈ Icc c d, ∀ y ∈ ball x₀ R,
        cylinderOperator c d (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
          A drift u t y = potential t y * u t y) →
      (∀ t ∈ Icc c d, ∀ y ∈ closedBall x₀ R, 0 ≤ u t y) →
      (∀ t ∈ Icc c d, (∫⁻ y in ball x₀ R, ENNReal.ofReal
        (u t y * chartDensityOnE (g (-t)) p ((toEuclidean (E := E)).symm y))) ≤ 1) →
      ∀ t ∈ Icc c₁ d, ∀ y ∈ closedBall x₀ r, |u t y| ≤ B := by
  intro A drift potential
  let Ec := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let W := (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target
  let ρ := fun t y => chartDensityOnE (g (-t)) p ((toEuclidean (E := E)).symm y)
  let P : (ℝ → Ec → ℝ) → Prop := fun u =>
    ContDiffOn ℝ ∞ (Function.uncurry u) (Icc c d ×ˢ W) ∧
    (∀ t ∈ Icc c d, ∀ y ∈ ball x₀ R,
      cylinderOperator c d (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
        A drift u t y = potential t y * u t y) ∧
    (∀ t ∈ Icc c d, ∀ y ∈ closedBall x₀ R, 0 ≤ u t y) ∧
    (∀ t ∈ Icc c d, (∫⁻ y in ball x₀ R, ENNReal.ofReal (u t y * ρ t y)) ≤ 1)
  have hs := reflected_adjoint_chart_coefficients_contDiffOn g hab hg had hcb p
  obtain ⟨hsym, ell, hell, he⟩ :=
    reflected_chart_uniform_ellipticity g hab hg had hcb p (isCompact_closedBall x₀ R) hball
  obtain ⟨C, hC, hcoeff⟩ := reflected_adjoint_first_coefficient_bound
    g hab (hcc.trans hcd) hg had hcb p (isCompact_closedBall x₀ R) hball
  obtain ⟨m, hm, hρ⟩ := reflected_chartDensity_lower_bound
    g hg had hcb p (isCompact_closedBall x₀ R) hball
  have hn' : 0 < Module.finrank ℝ Ec := by simpa [Ec] using hn
  obtain ⟨B, hB⟩ := exists_uniform_family_scalar_bound_of_slice_mass
    (β := {u // P u}) volume hn' hR hR1 hcc hcd hrR hell hC hm (by norm_num : (0 : ℝ) ≤ 1)
    x₀ ((isOpen_extChartAt_target p).preimage (toEuclidean (E := E)).symm.continuous) hball
    (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
    (fun _ => A) (fun _ => drift) (fun _ => potential) (fun u => u.val) (fun _ => ρ)
    (fun u => u.property.1)
    (fun _ => ⟨fun i j => (hs.1 i j).mono (prod_mono Subset.rfl
      (ball_subset_closedBall.trans hball)), hs.2.1.mono (prod_mono Subset.rfl
      (ball_subset_closedBall.trans hball)), hs.2.2.mono (prod_mono Subset.rfl
      (ball_subset_closedBall.trans hball))⟩)
    (fun _ t ht y hy => hsym t ht y (ball_subset_closedBall hy))
    (fun _ t ht y hy => he t ht y (ball_subset_closedBall hy))
    (fun _ t ht y hy => hcoeff t ht y (ball_subset_closedBall hy))
    (fun u => u.property.2.1) (fun u => u.property.2.2.1)
    (fun _ t ht y hy => hρ t ht y (ball_subset_closedBall hy))
    (fun u t ht => by simpa only [ENNReal.ofReal_one] using u.property.2.2.2 t ht)
  refine ⟨B, fun u hu heq hu0 hmass => ?_⟩
  exact hB ⟨u, hu, heq, hu0, hmass⟩
end RicciFlow.Geometry.Operator
