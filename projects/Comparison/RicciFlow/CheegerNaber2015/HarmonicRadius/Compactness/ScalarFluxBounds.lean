/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.Flux

/-! # A uniformly controlled scalar equation on the common Euclidean ball -/

noncomputable section
open Set Filter Metric Manifold
open scoped Topology Manifold ContDiff
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Curvature Tensor.Coordinates Tensor0SBundle

variable {n : ℕ}

/-- Local sizes needed for the energy comparison of two variable-coefficient equations. -/
structure ScalarFluxBounds (a : ModelIndex n → ModelIndex n → Coordinates n → ℝ)
    (u : Coordinates n → ℝ) (U : Set (Coordinates n)) (J K P B : ℝ) : Prop where
  coefficient_smooth : ∀ i j, ContDiffOn ℝ ∞ (a i j) U
  scalar_smooth : ContDiffOn ℝ ∞ u U
  coefficient_bound : ∀ x ∈ U, ∀ i j, |a i j x| ≤ K
  gradient_bound : ∀ x ∈ U, ∀ i, |partialDeriv i u x| ≤ J
  divergence_bound : ∀ x ∈ U, |coordinateDiv (coordinateFlux a u) x| ≤ P
  coercive : ∀ x ∈ U, ∀ d : ModelIndex n → ℝ,
    ∑ i, d i ^ 2 ≤ B * ∑ i, ∑ j, a i j x * d i * d j

variable {r : ℝ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric (𝓡 n) M}
    {o : M} {φ : OpenPartialHomeomorph (Coordinates n) M} {m L N : ℝ}

theorem IsChart.scalarFluxBounds [NeZero (Module.finrank ℝ (Coordinates n))]
    (h : IsChart g o r φ) (he : IsUniformlyEllipticOn g φ (ball 0 r) m L) (hr : r ≤ 1)
    (hRic : ∀ z : coordinateBall n r, Real.sqrt (normSq0S g (φ z) 2 (metricRicciAt g (φ z))) ≤ N)
    (l t : ModelIndex n) :
    ScalarFluxBounds (fun i j => parameterScalar (h.inverseEntry i j))
      (parameterScalar (h.metricEntry l t)) (ball 0 r) (coordinateJetBound n / r)
      (coordinateInverseBound n m) (fluxDivergenceBound n m L r N)
      (n * coordinateMetricBound n L) := by
  refine ⟨fun i j => contDiffOn_parameterScalar (h.contMDiff_inverseEntry i j),
    contDiffOn_parameterScalar (h.contMDiff_metricEntry l t), ?_, ?_, ?_, ?_⟩
  · intro y hy i j
    let z : coordinateBall n r := ⟨y, hy⟩
    change |parameterScalar (h.inverseEntry i j) (z : Coordinates n)| ≤ _
    rw [parameterScalar_apply, IsChart.inverseEntry, h.inner_grad_linearCoordinate]
    exact h.chartInvGram_bound he z i j
  · exact fun y hy i => h.partial_metricEntry_bound ⟨y, hy⟩ l t i
  · exact fun y hy => h.coordinateDiv_flux_metricEntry_bound he hr ⟨y, hy⟩ (hRic _) l t
  · intro y hy d
    let z : coordinateBall n r := ⟨y, hy⟩
    change _ ≤ _ * (∑ i, ∑ j, parameterScalar (h.inverseEntry i j) (z : Coordinates n) * d i * d j)
    simpa only [parameterScalar_apply] using h.inverseEntry_coercive he z d

end DifferentialGeometry.HarmonicRadius
