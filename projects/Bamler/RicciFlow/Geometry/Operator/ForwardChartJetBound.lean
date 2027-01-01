/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.ForwardChartJetBounds
import RicciFlow.Analysis.Parabolic.LocalCylinder.Jets

/-! # One original geometric bound for all finite actual forward jets -/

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
forward equation. The derivatives use the inner closed time interval,
including its top face. No jet equation is assumed. -/
theorem exists_uniform_forward_chart_mixed_jet_bound
    (g : ℝ → SmoothRiemannianMetric I M) {a a₁ b R r M₀ : ℝ}
    (hab : a < b)
    (hg : LocallySmoothOn g (Icc a b))
    (haa : a < a₁) (ha₁b : a₁ < b) (hrR : r < R) (hM₀ : 0 ≤ M₀)
    (p : M) (x₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (hball : closedBall x₀ R ⊆
      (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) (k m : ℕ) :
    let A := fun t y => Matrix.of (fun i j =>
      parabolicChartPrincipalCoefficient g p i j (parabolicPoint t y))
    let drift := fun t y => ∑ i, parabolicChartDriftCoefficient g p i
      (parabolicPoint t y) • EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i
    ∃ B : ℝ≥0, ∀ u : ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ,
      ContDiffOn ℝ ∞ (Function.uncurry u)
        (Icc a b ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) →
      (∀ t ∈ Icc a b, ∀ y ∈ ball x₀ R,
        cylinderOperator a b (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
          A drift u t y = 0) →
      (∀ t ∈ Icc a b, ∀ y ∈ closedBall x₀ R, |u t y| ≤ M₀) →
      ∀ t ∈ Icc a₁ b, ∀ y ∈ closedBall x₀ r,
        ‖iteratedFDeriv ℝ m (fun z => iteratedDerivWithin k
          (fun s => u s z) (Icc a₁ b) t) y‖ ≤ B := by
  intro A drift
  have hs := forward_chart_coefficients_contDiffOn g hab hg p
  obtain ⟨hsym, ell, hell, he⟩ :=
    forward_chart_uniform_ellipticity g hab hg p (isCompact_closedBall x₀ R) hball
  obtain ⟨C, hcoeff⟩ := forward_coefficient_jet_bound
    g hab hg p (isCompact_closedBall x₀ R) hball k (m + 2 * k)
  let B := mixedJetInteriorCoefficient (Module.finrank ℝ E) ell C k m
    (interiorCylinderRadius R r a a₁) (interiorCylinderRadius R r a a₁ / 2) * M₀
  refine ⟨Real.toNNReal B, ?_⟩
  intro u hu heq hb t ht y hy
  have hU := (isOpen_extChartAt_target (I := I) p).preimage (toEuclidean (E := E)).symm.continuous
  have hyU := hball (closedBall_subset_closedBall hrR.le hy)
  rw [RicciFlow.Analysis.Calculus.mixed_jet_time_restrict
    (Icc_subset_Icc haa.le le_rfl) (uniqueDiffOn_Icc ha₁b)
    (uniqueDiffOn_Icc hab) hU hu ht hyU]
  have h := coordinate_mixed_jet_bound_on_inner_cylinder haa ha₁b.le hrR hell C.coe_nonneg hM₀
    x₀ hU hball (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
    A drift (fun _ _ => 0) u k m hu
    (fun i j => (hs.1 i j).mono (prod_mono Subset.rfl (ball_subset_closedBall.trans hball)))
    (hs.2.mono (prod_mono Subset.rfl (ball_subset_closedBall.trans hball)))
    contDiffOn_const
    (fun s hs z hz => hsym s hs z (ball_subset_closedBall hz))
    (fun s hs z hz => he s hs z (ball_subset_closedBall hz))
    (fun s hs z hz i hi j hj => (hcoeff s hs z (ball_subset_closedBall hz) i hi j hj).1)
    (fun s hs z hz i hi j hj => (hcoeff s hs z (ball_subset_closedBall hz) i hi j hj).2)
    (by intro s hs z hz i hi j hj; simp [C.coe_nonneg])
    (by simpa only [zero_mul] using heq) hb t ht y hy
  exact h.trans (by simpa only [Fintype.card_fin] using Real.le_coe_toNNReal B)
end RicciFlow.Geometry.Operator
