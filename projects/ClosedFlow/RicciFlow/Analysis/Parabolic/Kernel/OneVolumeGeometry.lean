/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.CrossCenterVolume
import RicciFlow.Analysis.Parabolic.Davies.OneVolumeGaussianAlgebra
import RicciFlow.Analysis.Parabolic.Moser.BallVolumeNormalization

/-! # Actual one-volume Gaussian transfer under a Ricci lower bound -/
noncomputable section
open Bundle Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Parabolic

/-- Uniform coefficient for replacing the two-volume Gaussian denominator
by either one of its actual ball volumes. -/
def oneVolumeGaussianFactor (n : ℕ) (κ H Λ : ℝ) : ℝ :=
  (4 : ℝ) ^ n * Real.exp (2 * (Real.sqrt κ * ((n : ℝ) - 1)) * Real.sqrt H +
    4 * Λ * ((n : ℝ) + (Real.sqrt κ * ((n : ℝ) - 1)) * Real.sqrt H) ^ 2)

/-- The one-volume transfer coefficient is strictly positive. -/
theorem oneVolumeGaussianFactor_pos (n : ℕ) (κ H Λ : ℝ) :
    0 < oneVolumeGaussianFactor n κ H Λ := by
  unfold oneVolumeGaussianFactor
  positivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A two-volume Gaussian inequality for an actual complete metric implies
its one-volume form. The radius is the actual parabolic scale; every volume,
distance and Ricci tensor is geometric, and no noncollapsing is assumed. -/
theorem geometric_one_volume_gaussian
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (x y : M) {κ τ H₀ Λ C k : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 < τ) (hτH : τ ≤ H₀) (hΛ : 0 < Λ) (hC : 0 ≤ C)
    (hRic : ∀ z : M, ∀ v : TangentSpace I z, -κ * g.inner z v v ≤ ricciTensor g z v v)
    (hbound : k ≤ C /
      Real.sqrt ((riemannianVolumeMeasure I M g).real (riemannianBallOf g x (Real.sqrt τ)) *
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g y (Real.sqrt τ))) *
      Real.exp (-(riemannianEDistOf g x y).toReal ^ 2 / (8 * Λ * τ))) :
    k ≤ (C * oneVolumeGaussianFactor (Module.finrank ℝ E) κ H₀ Λ) /
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g x (Real.sqrt τ)) *
      Real.exp (-(riemannianEDistOf g x y).toReal ^ 2 / (16 * Λ * τ)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hnR : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hr : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hV (z : M) :
      0 < (riemannianVolumeMeasure I M g).real (riemannianBallOf g z (Real.sqrt τ)) :=
    riemannian_ball_volume_pos_of_compact_enclosure g z hr le_rfl
      (hc.closedEBall_isCompact z (Real.sqrt τ))
  have hRic' (z : M) (v : TangentSpace I z) :
      -(((Module.finrank ℝ E : ℝ) - 1) * (Real.sqrt κ) ^ 2) * g.inner z v v ≤
        ricciTensor g z v v := by
    rw [Real.sq_sqrt hκ]
    have hv : 0 ≤ g.inner z v v := by
      by_cases hv0 : v = 0
      · simp only [hv0, map_zero]
        exact le_rfl
      · exact (g.pos z v hv0).le
    exact (mul_le_mul_of_nonneg_right (by nlinarith :
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) ≤ -κ) hv).trans (hRic z v)
  have hvol := RicciFlow.Geometry.Comparison.cross_center_ball_volume_upper
    g hc hn x y (Real.sqrt_nonneg κ) hr (fun z _ v => hRic' z v)
  have hh := one_volume_gaussian_algebra (Module.finrank ℝ E)
    (a := Real.sqrt κ * ((Module.finrank ℝ E : ℝ) - 1))
    (d := (riemannianEDistOf g x y).toReal) (r := Real.sqrt τ) (R := Real.sqrt H₀)
    (mul_nonneg (Real.sqrt_nonneg κ) (by linarith)) ENNReal.toReal_nonneg hr
    (Real.sqrt_le_sqrt hτH) hΛ hC (hV x) (hV y) hvol
    (by simpa only [Real.sq_sqrt hτ.le] using hbound)
  rw [Real.sq_sqrt hτ.le] at hh
  convert hh using 1
  unfold oneVolumeGaussianFactor
  ring

end RicciFlow.Analysis.Parabolic
