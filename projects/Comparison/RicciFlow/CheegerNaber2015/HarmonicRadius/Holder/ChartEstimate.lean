/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.CutoffEquation
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.RicciFlatLimit

/-! # Interior first-derivative Hölder control in genuine harmonic charts with bounded Ricci -/

noncomputable section
open Set Filter Metric Manifold
open scoped Topology ContDiff Manifold NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Curvature Tensor0SBundle Tensor.Coordinates

variable {n : ℕ} [NeZero (Module.finrank ℝ (Coordinates n))] {r m L : ℝ} {M : ℕ → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Coordinates n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {o : ∀ i, M i}
    {φ : ∀ i, OpenPartialHomeomorph (Coordinates n) (M i)}

theorem exists_holderOnWith_chartMetric_fderiv (hr : r ≤ 1)
    (h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i)) {N : ℝ}
    (hR : ∀ s (z : coordinateBall n r),
      Real.sqrt (normSq0S (g s) (φ s z) 2 (metricRicciAt (g s) (φ s z))) ≤ N)
    {K : Set (Coordinates n)} (hK : IsCompact K) (hKU : K ⊆ ball 0 r) {α : ℝ≥0}
    (hα : 0 < α) (hα' : α < 1) (l t : ModelIndex n) : ∃ C, ∀ s,
      HolderOnWith C α (fderiv ℝ (parameterScalar ((h s).chart.metricEntry l t))) K := by
  let a s i j := parameterScalar ((h s).chart.inverseEntry i j)
  let u s := parameterScalar ((h s).chart.metricEntry l t)
  let U := ball (0 : Coordinates n) r
  have hb s := (h s).chart.scalarFluxBounds (h s).ellipticity hr (hR s) l t
  have hval : BoundedScalarFamilyOn U u := by
    apply boundedScalarFamilyOn_of_le (C := coordinateMetricBound n L)
    intro s x hx
    let z : coordinateBall n r := ⟨x, hx⟩
    change |parameterScalar _ (z : Coordinates n)| ≤ _
    rw [parameterScalar_apply]
    simpa only [chartGramMatrix_apply, chartBasisVecFiber_coordinateBall, IsChart.metricEntry] using
      (h s).chart.chartGram_bound (h s).ellipticity z l t
  let C := Real.toNNReal (inversePartialBound n m L r)
  let D := Real.toNNReal (∑ _i : ModelIndex n, (C : ℝ) * modelBasisBound n)
  have hLip s i j : LipschitzOnWith D (a s i j) U := by
    apply (convex_ball (0 : Coordinates n) r).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x hx => (((hb s).coefficient_smooth i j).contDiffAt (isOpen_ball.mem_nhds hx))
        |>.differentiableAt (by simp))
    intro x hx
    apply NNReal.coe_le_coe.mp
    apply (covector_norm_le_of_basis (fun _ => C) (fun k => ?_)).trans (Real.le_coe_toNNReal _)
    exact ((h s).chart.partial_inverseEntry_bound (h s).ellipticity ⟨x, hx⟩ i j k).trans
      (Real.le_coe_toNNReal _)
  have hsym s x (hx : x ∈ U) i j : a s i j x = a s j i x := by
    let z : coordinateBall n r := ⟨x, hx⟩
    change parameterScalar _ (z : Coordinates n) = parameterScalar _ (z : Coordinates n)
    simp only [parameterScalar_apply, IsChart.inverseEntry]
    apply ((h s).chart.coordinateMetric.symm ..)
  exact exists_holderOnWith_fderiv_of_scalarFluxBounds isOpen_ball
    (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)) hb hval hLip hsym hK hKU hα hα'

end DifferentialGeometry.HarmonicRadius
