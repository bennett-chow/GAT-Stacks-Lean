/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.GaussianLineFourier
import RicciFlow.VolumeDichotomy.ClosedLineSeparatedHeatEquation

/-! # The bounded caloric line modes with the original Fourier initial data -/

noncomputable section
open MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff NNReal
namespace RicciFlow.VolumeDichotomy

/-- Evolve a cosine prescribed at time s under the one-dimensional heat equation. -/
def closedLineHeatMode (s k θ t z : ℝ) : ℝ :=
  Real.exp (-(k ^ 2) * (t - s)) * Real.cos (k * z - θ)

theorem closedLineHeatMode_initial (s k θ z : ℝ) :
    closedLineHeatMode s k θ s z = Real.cos (k * z - θ) := by simp [closedLineHeatMode]

theorem closedLineHeatMode_abs_le_one {s t : ℝ} (hst : s ≤ t) (k θ z : ℝ) :
    |closedLineHeatMode s k θ t z| ≤ 1 := by
  rw [closedLineHeatMode, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)).trans
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg k))
      (sub_nonneg.mpr hst)))

theorem closedLineHeatMode_eq_gaussian {s t : ℝ} (hst : s ≤ t) (k θ z : ℝ) :
    closedLineHeatMode s k θ t z = ∫ w, Real.cos (k * w - θ)
      ∂gaussianReal z (2 * Real.toNNReal (t - s)) := by
  by_cases hk : k = 0
  · simp [hk, closedLineHeatMode]
  have heq (w : ℝ) : k * (w - θ / k) = k * w - θ := by field_simp
  have hi := integral_cos_sub_gaussianReal z k (θ / k) (2 * Real.toNNReal (t - s))
  simp only [heq, NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (sub_nonneg.mpr hst)] at hi
  unfold closedLineHeatMode
  rw [hi]
  congr 2
  ring

theorem closedLineHeatMode_hasDerivAt (s k θ t z : ℝ) :
    HasDerivAt (fun u => closedLineHeatMode s k θ u z)
      (deriv (deriv (closedLineHeatMode s k θ t)) z) t := by
  let A := Real.exp (-(k ^ 2) * (t - s))
  have hl (x : ℝ) : HasDerivAt (fun u : ℝ => k * u - θ) k x := by
    simpa using (((hasDerivAt_id x).const_mul k).sub_const θ)
  have hd (x : ℝ) : HasDerivAt (closedLineHeatMode s k θ t)
      (A * (-Real.sin (k * x - θ) * k)) x := (hl x).cos.const_mul A
  have hdd := (((hl z).sin.neg.mul_const k).const_mul A).deriv
  change deriv (fun x : ℝ => A * (-Real.sin (k * x - θ) * k)) z = _ at hdd
  rw [show deriv (closedLineHeatMode s k θ t) = _ from funext fun x => (hd x).deriv, hdd]
  have htime := (((((hasDerivAt_id t).sub_const s).const_mul (-(k ^ 2))).exp).mul_const
    (Real.cos (k * z - θ)))
  convert htime using 1 <;> dsimp [closedLineHeatMode, A]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The explicit bounded Gaussian mode times the horizontal heat evolution is
caloric on the regular product; it has the prescribed mixed Fourier seed. -/
theorem closedLine_mixed_heatMode_at_regular_point
    (g : SmoothRiemannianMetric I M) (b : C^∞⟮I, M; ℝ⟯) (U : ℝ → M → ℝ)
    (s k θ t : ℝ) (x : M) (hU : ContMDiff I 𝓘(ℝ) ∞ (U t))
    (hu : HasDerivAt (fun u => U u x) (laplacian (LeviCivita g) g (U t) x) t)
    (hlap : laplacian (LeviCivita g) g (b : M → ℝ) x = 0)
    (hunit : g.inner x (gradientFun g b x) (gradientFun g b x) = 1)
    (horth : g.inner x (gradientFun g (U t) x) (gradientFun g b x) = 0) :
    HasDerivAt (fun u => U u x * closedLineHeatMode s k θ u (b x))
      (laplacian (LeviCivita g) g (fun y => U t y * closedLineHeatMode s k θ t (b y)) x) t := by
  exact closedLine_separated_heat_at_regular_point g b U (closedLineHeatMode s k θ) t x
    hU (by unfold closedLineHeatMode; fun_prop) hu (closedLineHeatMode_hasDerivAt s k θ t _)
    hlap hunit horth

end RicciFlow.VolumeDichotomy
