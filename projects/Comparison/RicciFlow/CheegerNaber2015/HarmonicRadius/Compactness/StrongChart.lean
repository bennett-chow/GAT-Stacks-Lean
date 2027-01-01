/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.InverseContinuity
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.InteriorCauchy

/-! # Strong local compactness of the first jet of harmonic-chart metrics -/

noncomputable section
open Set Filter Metric Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Curvature Tensor0SBundle Tensor.Coordinates

/-- Uniformly elliptic centered harmonic charts with uniformly bounded Ricci
have a single locally uniformly convergent subsequence, simultaneously Cauchy
in the local Dirichlet energy for every coefficient and every compact subset. -/
theorem exists_chartMetric_energy_limit {n : ℕ} [NeZero (Module.finrank ℝ (Coordinates n))]
    {r m L R : ℝ} (hr : r ≤ 1) (M : ℕ → Type*)
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Coordinates n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (o : ∀ i, M i) (φ : ∀ i, OpenPartialHomeomorph (Coordinates n) (M i))
    (h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i))
    (hR : ∀ i (z : coordinateBall n r),
      Real.sqrt (normSq0S (g i) (φ i z) 2 (metricRicciAt (g i) (φ i z))) ≤ R) :
    ∃ (σ : ℕ → ℕ) (G : C(coordinateBall n r, MetricCoefficients n)), StrictMono σ ∧
      (∀ K : Set (coordinateBall n r), IsCompact K → TendstoUniformlyOn
        (fun i (z : coordinateBall n r) =>
          pullbackMetricCoefficients (g (σ i)) (φ (σ i)) (z : Coordinates n)) G atTop K) ∧
      LipschitzWith (coefficientLipschitzConstant n r) G ∧ (∀ z v w, G z v w = G z w v) ∧
      (∀ z v, m ^ 2 * ‖v‖ ^ 2 ≤ G z v v ∧ G z v v ≤ L ^ 2 * ‖v‖ ^ 2) ∧
      ∀ S : Set (Coordinates n), IsCompact S → S ⊆ ball 0 r → ∀ l t, ∀ ε > 0, ∃ N : ℕ,
        ∀ i ≥ N, ∀ j ≥ N,
        (∫ x in S, ∑ k, (partialDeriv k (parameterScalar ((h (σ i)).chart.metricEntry l t)) x -
          partialDeriv k (parameterScalar ((h (σ j)).chart.metricEntry l t)) x) ^ 2) < ε := by
  obtain ⟨σ, G, hσ, hc, hL, hs, he⟩ := exists_chartMetric_limit M g o φ h
  refine ⟨σ, G, hσ, hc, hL, hs, he, fun S hS hSU l t ε hε => ?_⟩
  apply gradient_energy_cauchy_of_scalar_flux
    (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)) (coordinateInverseBound_nonneg n m)
    (div_nonneg (coordinateJetBound_nonneg n) (h 0).chart.radius_pos.le)
    (fun i => (h (σ i)).chart.scalarFluxBounds (h (σ i)).ellipticity hr (hR _) l t)
    isOpen_ball _ hS hSU ε hε
  intro K hK hKU η hη
  obtain ⟨N, hN⟩ := chartEntries_uniformCauchyOn h hc hK hKU hη
  exact ⟨N, fun i hi j hj x hx =>
    ⟨(hN i hi j hj x hx l t).1, fun a b => (hN i hi j hj x hx a b).2⟩⟩

end DifferentialGeometry.HarmonicRadius
