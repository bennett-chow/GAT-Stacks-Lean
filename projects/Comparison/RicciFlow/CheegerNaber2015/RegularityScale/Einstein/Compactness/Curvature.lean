/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.Compactness.DiskJet

/-! # Convergence of the invariant Riemann curvature norm in original Einstein charts -/

noncomputable section
open Set Filter Manifold Metric
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.HarmonicRadius
open Analysis Geometry.Curvature Geometry.Operator Tensor.Coordinates

variable {n : ℕ} [NeZero (Module.finrank ℝ (Coordinates n))] {r m L : ℝ} {M : ℕ → Type*}
    [∀ s, TopologicalSpace (M s)] [∀ s, ChartedSpace (Coordinates n) (M s)]
    [∀ s, IsManifold (𝓡 n) ∞ (M s)] [∀ s, T2Space (M s)] [∀ s, SigmaCompactSpace (M s)]
    {g : ∀ s, SmoothRiemannianMetric (𝓡 n) (M s)} {o : ∀ s, M s}
    {φ : ∀ s, OpenPartialHomeomorph (Coordinates n) (M s)} {c : ℕ → ℝ}
    {h : ∀ s, IsEllipticChart (g s) m L (o s) r (φ s)}
    {G : C(coordinateBall n r, MetricCoefficients n)} {σ : ℕ → ℕ}
local notation "E" => Coordinates n
local notation "Idx" => ModelIndex n
local notation "U" => ball (0 : E) r

/-- The full curvature norm at the original basepoints converges to that of the smooth
metric identified by the harmonic-coordinate limit on any positive-radius subdisk. -/
theorem IsHolderChartLimit.tendsto_einstein_riemannCurvatureNorm
    (H : IsHolderChartLimit h σ G) (hr : r ≤ 1)
    (hE : ∀ s, HasEinsteinConstantOn (g s) (φ s '' U) (c s))
    {N : ℝ} (hc : ∀ s, |c s| ≤ N) {s : ℝ} (hs : 0 < s) {hsr : s ≤ r}
    {g₀ : SmoothRiemannianMetric (𝓡 n) (coordinateBall n s)} (HG : IsCoefficientMetric G hsr g₀) :
    Tendsto (fun i => riemannCurvatureNorm (g (σ i)) (o (σ i))) atTop
      (𝓝 (riemannCurvatureNorm g₀ ⟨0, mem_ball_self hs⟩)) := by
  let z : coordinateBall n r := ⟨0, mem_ball_self (h 0).chart.radius_pos⟩
  let w : coordinateBall n s := ⟨0, mem_ball_self hs⟩
  let J (i : ℕ) := diskMetricJet (h (σ i)).chart.coordinateMetric z
  let P := diskMetricJet g₀ w
  have hJi (i : ℕ) := ((h (σ i)).chart.representsDiskMetricJet z).entries
  have hP := (HG.representsDiskMetricJet w).entries
  have hpt (a b : Idx) := tendsto_chartEntries_at h H.locallyUniform z.property a b
  have hN (i : ℕ) : riemannCurvatureNorm (g (σ i)) (o (σ i)) =
      metricJetCurvatureNorm (modelBasis n) (J i) := by
    rw [← (h (σ i)).chart.center]
    change riemannCurvatureNorm (g (σ i)) (φ (σ i) z) = _
    rw [← (h (σ i)).chart.coordinateMetric_curvature,
      riemannCurvatureNorm_eq_metricJetCurvatureNorm]
    rfl
  have hN₀ : riemannCurvatureNorm g₀ w = metricJetCurvatureNorm (modelBasis n) P :=
    riemannCurvatureNorm_eq_metricJetCurvatureNorm g₀ w
  change Tendsto _ _ (𝓝 (riemannCurvatureNorm g₀ w))
  simp only [hN, hN₀]
  apply tendsto_metricJetCurvatureNorm_of_entries
  · intro i j
    simpa only [J, P, fun k => (hJi k).1 i j, hP.1 i j, IsChart.covariant, z, w] using (hpt i j).1
  · intro i j
    simpa only [J, P, fun k => (hJi k).2.1 i j, hP.2.1 i j] using (hpt i j).2
  · intro a i j
    simp only [J, P, fun k => (hJi k).2.2.1 a i j, hP.2.2.1 a i j]
    have hD := (H.fderiv_uniform {0} isCompact_singleton (singleton_subset_iff.mpr z.property)
      i j).tendsto_at (mem_singleton 0)
    exact ((continuous_id (X := E →L[ℝ] ℝ)).clm_apply (continuous_const
      (y := modelBasis n a))).continuousAt.tendsto.comp hD
  · intro a b i j
    simp only [J, P, fun k => (hJi k).2.2.2 a b i j, hP.2.2.2 a b i j]
    have hD := H.tendsto_einstein_hessian_center hr hE hc i j
    exact (((continuous_id (X := E →L[ℝ] E →L[ℝ] ℝ)).clm_apply (continuous_const
      (y := modelBasis n a))).clm_apply (continuous_const
        (y := modelBasis n b))).continuousAt.tendsto.comp hD

end DifferentialGeometry.HarmonicRadius
