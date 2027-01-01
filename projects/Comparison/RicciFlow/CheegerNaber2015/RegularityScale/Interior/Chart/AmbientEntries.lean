/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.Chart.MetricPoisson
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.Chart.CurvatureFromHessians
import RicciFlow.CheegerNaber2015.HarmonicRadius.ChartDistance

/-! # Metric coefficients and their invariant Hessians on the original geodesic balls -/

noncomputable section
open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M} {o : M} {r : ℝ}
    {φ : OpenPartialHomeomorph (Coordinates n) M} {m L : ℝ}

theorem IsChart.ball_subset_image (h : IsChart g o r φ)
    (he : IsUniformlyEllipticOn g φ (ball 0 r) m L) {R : ℝ} (hR : 0 < R) (hRr : R < m * r) :
    riemannianBallOf g o R ⊆ φ '' ball 0 r := by
  have hRm : R / m < r := (div_lt_iff₀ he.lower_pos).mpr (by linarith)
  obtain ⟨a, hRa, har⟩ := exists_between hRm
  have ha : 0 < a := (div_pos hR he.lower_pos).trans hRa
  intro y hy
  have hy' : riemannianEDistOf g (φ 0) y < ENNReal.ofReal (a * m) := by
    rw [h.center]
    exact lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal ((div_lt_iff₀ he.lower_pos).mp hRa).le)
  exact image_mono (ball_subset_ball har.le)
    (h.mem_image_and_edist_symm_of_edist_lt he 0 ha (by simpa using har) hy').1

/-- A total ambient scalar whose restriction to the chart image is the
corresponding pullback metric entry written at the inverse coordinates. -/
def ambientEntry (g : SmoothRiemannianMetric (𝓡 n) M)
    (φ : OpenPartialHomeomorph (Coordinates n) M) (i j : ModelIndex n) (y : M) : ℝ :=
  pullbackMetricCoefficients g φ (φ.symm y) (modelBasis n i) (modelBasis n j)

theorem IsChart.ambientEntry_param (h : IsChart g o r φ) (i j : ModelIndex n) :
    (fun z : coordinateBall n r => ambientEntry g φ i j (φ z)) = h.metricEntry i j := by
  funext z
  unfold ambientEntry IsChart.metricEntry
  rw [φ.left_inv (h.source_subset z.property), h.coordinateMetric_inner]
  rfl

omit [T2Space M] in
theorem IsChart.contMDiffOn_ambientEntry (h : IsChart g o r φ) (i j : ModelIndex n) :
    ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (ambientEntry g φ i j) (φ '' ball 0 r) := by
  have hc := contDiffOn_pullback_metric_coefficients g isOpen_ball h.smooth
  have hE := (hc.clm_apply (contDiffOn_const (c := modelBasis n i))).clm_apply
    (contDiffOn_const (c := modelBasis n j))
  apply hE.contMDiffOn.comp h.smooth_inverse
  rintro _ ⟨z, hz, rfl⟩
  change φ.symm (φ z) ∈ ball 0 r
  rwa [φ.left_inv (h.source_subset hz)]

theorem IsChart.normGradSq_ambientEntry_bound (h : IsChart g o r φ)
    (he : IsUniformlyEllipticOn g φ (ball 0 r) m L) {y : M} (hy : y ∈ φ '' ball 0 r)
    (i j : ModelIndex n) :
    normGradSqFun g (ambientEntry g φ i j) y ≤ (coordinateGradientBound n m / r) ^ 2 := by
  obtain ⟨w, hw, rfl⟩ := hy
  let z : coordinateBall n r := ⟨w, hw⟩
  have hg := h.normGradSq_param z
    (((h.contMDiffOn_ambientEntry i j).contMDiffAt
      (h.coordinateDiffeomorph.open_target.mem_nhds ⟨w, hw, rfl⟩)).mdifferentiableAt (by simp))
  rw [h.ambientEntry_param] at hg
  rw [← hg]
  have hb := h.grad_metricEntry_bound he z i j
  exact (Real.sqrt_le_iff.mp hb).2

variable [SigmaCompactSpace M]

theorem IsChart.laplacian_ambientEntry_bound [NeZero (Module.finrank ℝ (Coordinates n))]
    (h : IsChart g o r φ) (he : IsUniformlyEllipticOn g φ (ball 0 r) m L)
    (hr : r ≤ 1) {y : M} (hy : y ∈ φ '' ball 0 r) {N : ℝ}
    (hRic : Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ N) (i j : ModelIndex n) :
    |laplacian (LeviCivita g) g (ambientEntry g φ i j) y| ≤
      coordinatePoissonBound n m L N / r ^ 2 := by
  obtain ⟨w, hw, rfl⟩ := hy
  let z : coordinateBall n r := ⟨w, hw⟩
  have hh := h.laplacian_param (h.contMDiffOn_ambientEntry i j) z
  rw [h.ambientEntry_param] at hh
  rw [← hh]
  exact h.laplacian_metricEntry_bound he hr z hRic i j

theorem IsChart.curvature_le_ambientHessians (h : IsChart g o r φ)
    (he : IsUniformlyEllipticOn g φ (ball 0 r) m L) {y : M} (hy : y ∈ φ '' ball 0 r) :
    riemannCurvatureNorm g y ≤ curvatureJetRemainder n m L / r ^ 2 +
      curvatureHessianFactor n m L * ∑ i : ModelIndex n, ∑ j : ModelIndex n,
        Real.sqrt (normSq0S g y 2 (hessTensorAt g (ambientEntry g φ i j) y)) := by
  obtain ⟨w, hw, rfl⟩ := hy
  let z : coordinateBall n r := ⟨w, hw⟩
  have hh (i j : ModelIndex n) := h.normSq_hessian_param (h.contMDiffOn_ambientEntry i j) z
  simp only [h.ambientEntry_param] at hh
  have hb := h.curvature_le_entryHessianSum he z
  simpa only [IsChart.entryHessianSum, hh] using hb

end DifferentialGeometry.HarmonicRadius
