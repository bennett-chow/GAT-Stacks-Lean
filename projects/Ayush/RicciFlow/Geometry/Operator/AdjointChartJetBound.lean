/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.AdjointChartJetBounds
import RicciFlow.Analysis.Parabolic.LocalCylinder.Jets

/-! # One original geometric bound for all finite actual adjoint jets -/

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

/-- The original metric, compact cylinder and scalar bound determine a common
bound for every finite actual mixed jet of every smooth solution of the actual
reflected adjoint equation. The derivatives use the inner closed time interval,
including its top face. No jet equation is assumed. -/
theorem exists_uniform_adjoint_chart_mixed_jet_bound
    (g : ℝ → SmoothRiemannianMetric I M) {a b c c₁ d R r M₀ : ℝ}
    (hab : a < b)
    (hg : LocallySmoothOn g (Icc a b)) (had : a ≤ -d) (hcb : -c ≤ b)
    (hcc : c < c₁) (hcd : c₁ < d) (hrR : r < R) (hM₀ : 0 ≤ M₀)
    (p : M) (x₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (hball : closedBall x₀ R ⊆
      (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) (k m : ℕ) :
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
      (∀ t ∈ Icc c d, ∀ y ∈ closedBall x₀ R, |u t y| ≤ M₀) →
      ∀ t ∈ Icc c₁ d, ∀ y ∈ closedBall x₀ r,
        ‖iteratedFDeriv ℝ m (fun z => iteratedDerivWithin k
          (fun s => u s z) (Icc c₁ d) t) y‖ ≤ B := by
  intro A drift potential
  have hs := reflected_adjoint_chart_coefficients_contDiffOn g hab hg had hcb p
  obtain ⟨hsym, ell, hell, he⟩ :=
    reflected_chart_uniform_ellipticity g hab hg had hcb p (isCompact_closedBall x₀ R) hball
  obtain ⟨C, hcoeff⟩ := reflected_adjoint_coefficient_jet_bound
    g hab (hcc.trans hcd) hg had hcb p (isCompact_closedBall x₀ R) hball k (m + 2 * k)
  let B := mixedJetInteriorCoefficient (Module.finrank ℝ E) ell C k m
    (interiorCylinderRadius R r c c₁) (interiorCylinderRadius R r c c₁ / 2) * M₀
  refine ⟨Real.toNNReal B, ?_⟩
  intro u hu heq hb t ht y hy
  have hU := (isOpen_extChartAt_target (I := I) p).preimage (toEuclidean (E := E)).symm.continuous
  have hyU := hball (closedBall_subset_closedBall hrR.le hy)
  rw [RicciFlow.Analysis.Calculus.mixed_jet_time_restrict
    (Icc_subset_Icc hcc.le le_rfl) (uniqueDiffOn_Icc hcd)
    (uniqueDiffOn_Icc (hcc.trans hcd)) hU hu ht hyU]
  have h := coordinate_mixed_jet_bound_on_inner_cylinder hcc hcd.le hrR hell C.coe_nonneg hM₀
    x₀ hU hball (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
    A drift potential u k m hu
    (fun i j => (hs.1 i j).mono (prod_mono Subset.rfl (ball_subset_closedBall.trans hball)))
    (hs.2.1.mono (prod_mono Subset.rfl (ball_subset_closedBall.trans hball)))
    (hs.2.2.mono (prod_mono Subset.rfl (ball_subset_closedBall.trans hball)))
    (fun s hs z hz => hsym s hs z (ball_subset_closedBall hz))
    (fun s hs z hz => he s hs z (ball_subset_closedBall hz))
    (fun s hs z hz i hi j hj => (hcoeff s hs z (ball_subset_closedBall hz) i hi j hj).1)
    (fun s hs z hz i hi j hj => (hcoeff s hs z (ball_subset_closedBall hz) i hi j hj).2.1)
    (fun s hs z hz i hi j hj => (hcoeff s hs z (ball_subset_closedBall hz) i hi j hj).2.2)
    heq hb t ht y hy
  exact h.trans (by simpa only [Fintype.card_fin] using Real.le_coe_toNNReal B)
end RicciFlow.Geometry.Operator
