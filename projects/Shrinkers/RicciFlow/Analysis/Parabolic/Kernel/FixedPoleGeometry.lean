/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.FixedCenterVolumeScale
import RicciFlow.Analysis.Parabolic.Kernel.OneVolumeGeometry

/-! # Fixed-pole dimensional Gaussian normalization -/
noncomputable section
open Bundle Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- At a fixed center, the actual one-volume Gaussian has the dimensional
power tau^(-n/2), with a coefficient depending only on the displayed parameters
and one actual positive base-ball volume. No injectivity bound is required. -/
theorem geometric_fixed_pole_gaussian
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (x y : M) {κ τ H₀ Λ C k : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 < τ) (hτH : τ ≤ H₀) (hC : 0 ≤ C)
    (hRic : ∀ z ∈ riemannianBallOf g x (Real.sqrt H₀), ∀ v : TangentSpace I z,
      -κ * g.inner z v v ≤ ricciTensor g z v v)
    (hbound : k ≤ C /
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g x (Real.sqrt τ)) *
      Real.exp (-(riemannianEDistOf g x y).toReal ^ 2 / (16 * Λ * τ))) :
    k ≤ (C * Real.exp (Real.sqrt κ * ((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt H₀) *
      (2 * Real.sqrt H₀) ^ Module.finrank ℝ E /
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g x (Real.sqrt H₀))) *
      τ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-(riemannianEDistOf g x y).toReal ^ 2 / (16 * Λ * τ)) := by
  have hnR : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hRic' (z : M) (hz : z ∈ riemannianBallOf g x (Real.sqrt H₀))
      (v : TangentSpace I z) :
      -(((Module.finrank ℝ E : ℝ) - 1) * (Real.sqrt κ) ^ 2) * g.inner z v v ≤
        ricciTensor g z v v := by
    rw [Real.sq_sqrt hκ]
    have hv : 0 ≤ g.inner z v v := by
      by_cases hv0 : v = 0
      · simp only [hv0, map_zero]
        exact le_rfl
      · exact (g.pos z v hv0).le
    exact (mul_le_mul_of_nonneg_right (by nlinarith :
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) ≤ -κ) hv).trans (hRic z hz v)
  have hv := RicciFlow.Geometry.Comparison.inverse_ball_volume_at_small_radius
    g hc hn x (Real.sqrt_nonneg κ) (Real.sqrt_pos.mpr hτ) (Real.sqrt_le_sqrt hτH) hRic'
  have hm := mul_le_mul_of_nonneg_left hv hC
  have he := RicciFlow.Geometry.Comparison.inverse_sqrt_radius_power (Module.finrank ℝ E) hτ
  have hcoef : C /
      (riemannianVolumeMeasure I M g).real (riemannianBallOf g x (Real.sqrt τ)) ≤
      (C * Real.exp (Real.sqrt κ * ((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt H₀) *
        (2 * Real.sqrt H₀) ^ Module.finrank ℝ E /
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g x (Real.sqrt H₀))) *
        τ ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    rw [← he]
    convert hm using 1 <;> ring
  exact hbound.trans (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le)

end RicciFlow.Analysis.Parabolic
