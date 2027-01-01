/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.CutoffAnnulus
import RicciFlow.CheegerJiangNaber.Heat.LogBounds
import RicciFlow.CheegerJiangNaber.Entropy.SpatialIntegrability
import RicciFlow.Geometry.Operator.CompactGreen
import RicciFlow.Analysis.Estimates.GaussianAnnulus

/-! Pointwise control and actual integrability of the entropy boundary density.
The estimates are conditional on the pointwise bounds from Theorem 4.14. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Riemannian Integral.Measure
open RicciFlow.Geometry.Operator RicciFlow.Analysis

/-- A uniform pointwise envelope on the cutoff annulus. -/
def entropyBoundaryEnvelope (n : ℕ) (C Ccut δ t : ℝ) : ℝ :=
  Ccut * δ ^ 2 * (4 * Real.pi) ^ (-(n : ℝ) / 2) * t ^ (-(n : ℝ) / 2) * Real.exp C *
    (4 * C + n + 18 / (δ ^ 2 * t)) * Real.exp (-1 / (24 * (δ ^ 2 * t)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I M}
  {p : M} {δ Ccut : ℝ}

omit [SigmaCompactSpace M] in
/-- The slightly larger open ball contains the whole cutoff-Laplacian support. -/
theorem EntropyCutoff.laplacian_support_subset_triple (A : EntropyCutoff g p δ Ccut)
    (hδ : 0 < δ) : Function.support (laplacian (LeviCivita g) g A.value) ⊆
      riemannianBallOf g p (3 * δ⁻¹) := by
  intro y hy
  have hb := (A.laplacian_ne_zero_annulus hy).2
  have hi : 0 < δ⁻¹ := inv_pos.mpr hδ
  exact hb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 3 * δ⁻¹)).mpr
    (by linarith : 2 * δ⁻¹ < 3 * δ⁻¹))

/-- The entropy boundary density is pointwise bounded by an explicit Gaussian
envelope; points outside the Laplacian support contribute zero. -/
theorem EntropyCutoff.boundary_integrand_abs_le [ConnectedSpace M]
    (A : EntropyCutoff g p δ Ccut) (K : PositiveHeatKernel g) (n : ℕ)
    {C t : ℝ} (hC : 0 ≤ C) (hCcut : 0 ≤ Ccut) (hδ : 0 < δ) (ht : 0 < t)
    {x : M} (hx : x ∈ riemannianBallOf g p (δ⁻¹ / 2))
    (hlog : ∀ y ∈ riemannianBallOf g p (3 * δ⁻¹), GaussianLogBoundsAt g n K.density C t x y)
    (y : M) :
    |pointedEntropyDensity g n K.density t x y * laplacian (LeviCivita g) g A.value y *
      K.density t x y| ≤ entropyBoundaryEnvelope n C Ccut δ t := by
  by_cases hy : laplacian (LeviCivita g) g A.value y = 0
  · rw [hy, mul_zero, zero_mul, abs_zero]
    unfold entropyBoundaryEnvelope
    positivity
  have he := hlog y (A.laplacian_support_subset_triple hδ hy)
  have hW := he.entropy_abs_le ht
  have hρ := K.density_le_of_log_lower n ht x y he.lower
  have hΔ := A.abs_laplacian_le y
  have hρ0 := (K.positive t ht x y).le
  have hd := A.laplacian_support_distance_bounds hδ hx hy
  have hg := annular_entropy_gaussian_bound hδ ht
    (by positivity : 0 ≤ 4 * C + n) hd.1 hd.2
  let P := Ccut * δ ^ 2 * (4 * Real.pi) ^ (-(n : ℝ) / 2) *
    t ^ (-(n : ℝ) / 2) * Real.exp C
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  rw [abs_mul, abs_mul, abs_of_pos (K.positive t ht x y)]
  calc
    _ ≤ (4 * C + n + 2 * (riemannianEDistOf g x y).toReal ^ 2 / t) *
        (Ccut * δ ^ 2) * ((4 * Real.pi) ^ (-(n : ℝ) / 2) * t ^ (-(n : ℝ) / 2) *
          Real.exp C * Real.exp (-((riemannianEDistOf g x y).toReal ^ 2 / (6 * t)))) := by
      gcongr
    _ = P * ((4 * C + n + 2 * (riemannianEDistOf g x y).toReal ^ 2 / t) *
        Real.exp (-((riemannianEDistOf g x y).toReal ^ 2 / (6 * t)))) := by
      dsimp only [P]
      ring
    _ ≤ P * ((4 * C + n + 18 / (δ ^ 2 * t)) *
        Real.exp (-1 / (24 * (δ ^ 2 * t)))) := mul_le_mul_of_nonneg_left hg hP
    _ = _ := by unfold entropyBoundaryEnvelope; dsimp only [P]; ring

variable [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual Riemannian-density boundary expression is integrable at positive
times by smoothness and compact support, independently of the Gaussian estimates. -/
theorem EntropyCutoff.integrable_boundary_density (A : EntropyCutoff g p δ Ccut)
    (K : PositiveHeatKernel g) (n : ℕ) {t : ℝ} (ht : 0 < t) (x : M) :
    Integrable (fun y => pointedEntropyDensity g n K.density t x y *
      laplacian (LeviCivita g) g A.value y * K.density t x y)
      (riemannianVolumeMeasure I M g) := by
  let : IsLocallyFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure g
  exact (((K.entropyDensity_continuous n ht x).mul (laplacian_continuous g A.smooth)).mul
    (K.spatial_smooth t ht x).continuous).integrable_of_hasCompactSupport
      ((laplacian_hasCompactSupport g A.smooth A.compact_support).mul_left.mul_right)

end CheegerJiangNaber
