/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Comparison.RealBallAverages

/-! Transfer normalized nonnegative energies from a selected dyadic heat
time back to the source ball with an explicit dimension-only loss. -/

noncomputable section
open Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure BonnetMyers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- For s in [r²,2r²], the average on B(2r) is controlled by the average
on B(2√s) using actual Ricci volume comparison. -/
theorem real_ball_average_le_of_dyadic_heat_time (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {δ r s : ℝ} (hδ : 0 ≤ δ) (hr : 0 < r)
    (hs : s ∈ Icc (r ^ 2) (2 * r ^ 2)) (hscale : δ * (2 * Real.sqrt s) ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (x : M) {F : M → ℝ} (hF0 : ∀ y, 0 ≤ F y)
    (hFi : IntegrableOn F (riemannianBallOf g x (2 * Real.sqrt s))
      (riemannianVolumeMeasure I M g)) :
    (∫ y, F y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x (2 * r)]) ≤
      (Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * 2 ^ Module.finrank ℝ E) *
      ∫ y, F y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x (2 * Real.sqrt s)] := by
  have hs0 : 0 ≤ s := (sq_nonneg r).trans hs.1
  have hsq := Real.sq_sqrt hs0
  have hsr : r ≤ Real.sqrt s := by nlinarith only [hs.1, Real.sqrt_nonneg s, hr, hsq]
  have hrs : Real.sqrt s ≤ 2 * r := by nlinarith only [hs.2, Real.sqrt_nonneg s, hr, hsq]
  have hb := real_ball_average_le_of_curvature_scale g hg hδ hRic x
    (by positivity : 0 < 2 * r) (by linarith : 2 * r ≤ 2 * Real.sqrt s) hscale hF0 hFi
  have hratio : (2 * Real.sqrt s) / (2 * r) ≤ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * r)).mpr
    linarith
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg hF0)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hratio _) (Real.exp_pos _).le

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
