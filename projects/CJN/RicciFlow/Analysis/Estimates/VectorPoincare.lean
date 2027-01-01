/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalPoincareL2
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.HyperbolicDimension
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Normalized vector Poincare estimates with actual coordinate averages.
The constant depends on ambient dimension and the curvature-scale bound.
Retaining the full coordinate gradient energy avoids a target-rank loss. -/

noncomputable section
open Bundle Manifold Set MeasureTheory WithLp
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison Integral.Measure

/-- Explicit normalized Poincare factor under the bound `κ r ≤ a`. -/
def normalizedL2PoincareConstant (n : ℕ) (a : ℝ) : ℝ :=
  8 * 2 ^ (n - 1) * 3 ^ n * Real.exp (5 * a * ((n - 1 : ℕ) : ℝ))

/-- The Poincare factor is positive for every numerical input. -/
theorem normalizedL2PoincareConstant_pos (n : ℕ) (a : ℝ) :
    0 < normalizedL2PoincareConstant n a := by
  unfold normalizedL2PoincareConstant
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Scalar normalized Poincare with the actual average and a proved
exponential-power volume loss. All integrability follows from the buffer. -/
theorem integral_cond_sub_average_sq_le_uniform_gradient
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (p : M) {κ r ρ a : ℝ}
    (hκ : 0 ≤ κ) (hr : 0 < r) (hρ : 3 * r < ρ) (hscale : κ * r ≤ a)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) 1 f (riemannianBallOf g p ρ)) :
    (∫ x, (f x - ∫ y, f y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) ^ 2
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) ≤
      normalizedL2PoincareConstant (Module.finrank ℝ E) a * r ^ 2 *
        ∫ y, g.inner y (gradFun g f y) (gradFun g f y)
          ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p (3 * r)] := by
  let n := Module.finrank ℝ E
  let m : ℝ := ((n - 1 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hn1 : 1 ≤ n := by dsimp [n]; omega
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g p (3 * r))
      (((n - 1 : ℕ) : ℝ) * (-(κ ^ 2))) := by
    intro x _ v
    simpa only [Nat.cast_sub hn1, Nat.cast_one, mul_neg, neg_mul] using hRic x v
  have hp := integral_cond_sub_ball_average_sq_le_gradient_sq g hg hn p hκ hr hρ hRic' hf
  let Q := hyperbolicRadialVolume κ (n - 1) (3 * r) /
    hyperbolicRadialVolume κ (n - 1) r
  have hQ0 : 0 ≤ Q := (div_pos (hyperbolicRadialVolume_pos hκ (by positivity))
    (hyperbolicRadialVolume_pos hκ hr)).le
  have hQ : Q ≤ Real.exp (3 * a * m) * 3 ^ n := by
    have hb := hyperbolicRadialVolume_ratio_le_power (n - 1) hκ hr (by linarith : r ≤ 3 * r)
    rw [show 3 * r / r = (3 : ℝ) by field_simp, Nat.sub_add_cancel hn1] at hb
    apply hb.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hscale hm
    dsimp [m] at *
    nlinarith
  have he : Real.exp (κ * m * (2 * r)) ≤ Real.exp (2 * a * m) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hscale hm]
  have hc : (8 * r ^ 2 * ((2 : ℝ) ^ (n - 1) * Real.exp (κ * m * (2 * r)))) * Q ≤
      normalizedL2PoincareConstant n a * r ^ 2 := by
    have hs := mul_le_mul he hQ hQ0 (Real.exp_pos _).le
    have ht := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ 8 * r ^ 2 * (2 : ℝ) ^ (n - 1) by positivity)
    have hexp : Real.exp (2 * a * m) * Real.exp (3 * a * m) = Real.exp (5 * a * m) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp [normalizedL2PoincareConstant]
    calc
      _ ≤ (8 * r ^ 2 * (2 : ℝ) ^ (n - 1)) *
          (Real.exp (2 * a * m) * (Real.exp (3 * a * m) * 3 ^ n)) := by
        nlinarith only [ht]
      _ = _ := by rw [← mul_assoc (Real.exp _) (Real.exp _) _, hexp]; ring
  have hgrad : 0 ≤ ∫ y, g.inner y (gradFun g f y) (gradFun g f y)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p (3 * r)] :=
    integral_nonneg (fun y => metric_inner_self_nonneg g y _)
  exact hp.trans (mul_le_mul_of_nonneg_right hc hgrad)


/-- The vector Poincare inequality has no target-rank factor when the full
coordinate gradient energy is retained. The translation is the vector of
actual normalized coordinate averages. -/
theorem integral_cond_norm_sub_average_sq_le_uniform_gradient
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (p : M) {κ r ρ a : ℝ}
    (hκ : 0 ≤ κ) (hr : 0 < r) (hρ : 3 * r < ρ) (hscale : κ * r ≤ a)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * κ ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ}
    (hu : ∀ j, ContMDiffOn I 𝓘(ℝ) 1 (u j) (riemannianBallOf g p ρ)) :
    (∫ x, ‖toLp 2 (fun j => u j x - ∫ y, u j y
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r])‖ ^ 2
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p r]) ≤
      normalizedL2PoincareConstant (Module.finrank ℝ E) a * r ^ 2 *
        ∑ j, ∫ y, g.inner y (gradFun g (u j) y) (gradFun g (u j) y)
          ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p (3 * r)] := by
  let μ := riemannianVolumeMeasure I M g
  let ν := μ[|riemannianBallOf g p r]
  let m : Fin k → ℝ := fun j => ∫ y, u j y ∂ν
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hsub : riemannianClosedBallOf g p r ⊆ riemannianBallOf g p ρ := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < ρ) |>.mpr
      (by linarith : r < ρ))
  have hi (j : Fin k) : Integrable (fun x => (u j x - m j) ^ 2) ν := by
    have hc : ContinuousOn (fun x => (u j x - m j) ^ 2) (riemannianClosedBallOf g p r) :=
      ((hu j).continuousOn.mono hsub |>.sub continuousOn_const).pow 2
    have hi : IntegrableOn (fun x => (u j x - m j) ^ 2) (riemannianBallOf g p r) μ :=
      (hc.integrableOn_compact (hg.closedEBall_isCompact p r) (μ := μ)).mono_set
      (fun x hx => (show riemannianEDistOf g p x < ENNReal.ofReal r from hx).le)
    simpa only [ν, ProbabilityTheory.cond, Measure.restrict_apply_univ] using hi.to_average
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun j _ => hi j), Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => integral_cond_sub_average_sq_le_uniform_gradient
    g hg hn p hκ hr hρ hscale hRic (hu j))

end RicciFlow.Analysis.Estimates
