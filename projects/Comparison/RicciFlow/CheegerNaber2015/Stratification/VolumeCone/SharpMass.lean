/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.PinchedProfile

/-! Asymptotic equality in radial measure contraction on a pinched window. -/
noncomputable section

open Manifold Filter Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
private local instance (i : ℕ) : MeasurableSpace (M i) := borel (M i)
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩


/-- The contraction Jacobian upper bound times the target volume approaches the source volume. -/
theorem eventually_sharp_radial_mass (hn : 1 ≤ n)
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ))) (o : ∀ i, M i)
    {t L δ : ℕ → ℝ} (ht : ∀ i, 0 < t i) (htlim : Tendsto t atTop (𝓝 0))
    (hL : Tendsto L atTop atTop) (hδlim : Tendsto δ atTop (𝓝 0))
    (hpin : ∀ i, logVolumeRatio (g i) 1 (o i) (L i * t i) -
      logVolumeRatio (g i) 1 (o i) (t i / L i) ≤ δ i)
    {a R κ : ℝ} (ha : 0 < a) (hR : 0 < R) (hκ : 0 < κ) :
    ∀ᶠ i in atTop,
      let μ := riemannianVolumeMeasure (𝓡 n) (M i) (g i)
      let B := riemannianBallOf (g i) (o i)
      (a⁻¹^n * Real.exp (((n-1 : ℕ) : ℝ) * (t i * R))) * μ.real (B (t i * (a*R))) ≤
        (1 + κ) * μ.real (B (t i * R)) := by
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using (show n ≠ 0 by omega)⟩
  let V := fun i r => (riemannianVolumeMeasure (𝓡 n) (M i) (g i)).real
    (riemannianBallOf (g i) (o i) (t i * r))
  let C := fun i => a⁻¹^n * Real.exp (((n-1 : ℕ) : ℝ) * (t i * R))
  have hrat := tendsto_ball_volume_ratio_of_pinched_window M hn g hg hRic o ht htlim hL hδlim hpin
    hR (mul_pos ha hR)
  have hrat' : Tendsto (fun i => V i (a*R) / V i R) atTop (𝓝 (a^n)) := by
    simpa only [V, mul_div_cancel_right₀ _ hR.ne'] using hrat
  have hC : Tendsto C atTop (𝓝 (a⁻¹^n)) := by
    have H := Real.continuous_exp.continuousAt.tendsto.comp
      ((htlim.mul_const R).const_mul ((n-1 : ℕ) : ℝ))
    simpa only [C, Function.comp_apply, zero_mul, mul_zero, Real.exp_zero, mul_one] using
      H.const_mul (a⁻¹^n)
  have H : Tendsto (fun i => C i * (V i (a*R) / V i R)) atTop (𝓝 1) := by
    simpa only [inv_pow, inv_mul_cancel₀ (pow_ne_zero n ha.ne')] using hC.mul hrat'
  filter_upwards [H.eventually_le_const (show 1 < 1 + κ by linarith)] with i hi
  have hV : 0 < V i R := riemannianBall_volume_real_pos (g i) (hg i) _ (mul_pos (ht i) hR)
  rw [← mul_div_assoc] at hi
  exact (div_le_iff₀ hV).mp hi

end DifferentialGeometry
