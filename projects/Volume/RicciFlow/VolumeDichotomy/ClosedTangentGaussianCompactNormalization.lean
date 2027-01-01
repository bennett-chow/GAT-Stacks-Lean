/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianCompactBallVolume
import RicciFlow.Analysis.Parabolic.Kernel.FixedPoleGeometry
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-! # Uniform-center dimensional normalization of a finite physical Gaussian

This supplies a finite starting constant on one compact slice. It does not
assert that this initial constant is uniform over distinct closed source rows.
-/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual two-volume Gaussian normalization on a compact metric has a
finite coefficient before every center and every smaller parabolic scale. -/
theorem compact_two_volume_gaussian_dimensional_normalization
    (g : SmoothRiemannianMetric I M)
    (hn : 2 ≤ Module.finrank ℝ E) {κ H₀ Λ C : ℝ}
    (hκ : 0 ≤ κ) (hH : 0 < H₀) (hΛ : 0 < Λ) (hC : 0 ≤ C)
    (hRic : ∀ z : M, ∀ v : TangentSpace I z,
      -κ * g.inner z v v ≤ ricciTensor g z v v) :
    ∃ A, 0 < A ∧ ∀ (x y : M) (τ k : ℝ), 0 < τ → τ ≤ H₀ →
      k ≤ C / Real.sqrt
        ((riemannianVolumeMeasure I M g).real (riemannianBallOf g x (Real.sqrt τ)) *
          (riemannianVolumeMeasure I M g).real (riemannianBallOf g y (Real.sqrt τ))) *
        Real.exp (-(riemannianEDistOf g x y).toReal ^ 2 / (8 * Λ * τ)) →
      k ≤ A * τ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(riemannianEDistOf g x y).toReal ^ 2 / (16 * Λ * τ)) := by
  have hc := RiemannianMetricComplete.of_compact g
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let μ := riemannianVolumeMeasure I M g
  let := riemannianVolumeMeasure_isOpenPosMeasure g
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  obtain ⟨c, hcpos, hcv⟩ := exists_uniform_positive_ball_measure μ (Real.sqrt_pos.mpr hH)
  have hvol (x : M) : c ≤ μ.real (riemannianBallOf g x (Real.sqrt H₀)) := by
    convert hcv x using 1
    congr 1
    ext y
    change edist x y < ENNReal.ofReal (Real.sqrt H₀) ↔ dist y x < Real.sqrt H₀
    rw [edist_lt_ofReal, dist_comm]
  let C₁ := C * oneVolumeGaussianFactor (Module.finrank ℝ E) κ H₀ Λ
  let N := C₁ * Real.exp (Real.sqrt κ * ((Module.finrank ℝ E : ℝ) - 1) *
    Real.sqrt H₀) * (2 * Real.sqrt H₀) ^ Module.finrank ℝ E
  have hC₁ : 0 ≤ C₁ := mul_nonneg hC (oneVolumeGaussianFactor_pos _ _ _ _).le
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  refine ⟨N / c + 1, by positivity, ?_⟩
  intro x y τ k hτ hτH hbound
  have h₁ := geometric_one_volume_gaussian g hc hn x y hκ hτ hτH hΛ hC hRic hbound
  have h₂ := geometric_fixed_pole_gaussian g hc hn x y hκ hτ hτH hC₁
    (fun z _ v => hRic z v) h₁
  change k ≤ (N / μ.real (riemannianBallOf g x (Real.sqrt H₀))) *
    τ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (-(riemannianEDistOf g x y).toReal ^ 2 / (16 * Λ * τ)) at h₂
  have hcoef : N / μ.real (riemannianBallOf g x (Real.sqrt H₀)) ≤ N / c + 1 :=
    (div_le_div_of_nonneg_left hN hcpos (hvol x)).trans (by linarith)
  exact h₂.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef (Real.rpow_pos_of_pos hτ _).le)
    (Real.exp_pos _).le)

end RicciFlow.VolumeDichotomy
