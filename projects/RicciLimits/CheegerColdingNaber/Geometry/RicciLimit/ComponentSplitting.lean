/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.HessianIntegrability
import CheegerColdingNaber.Geometry.Measure.BallProbability
import CheegerColdingNaber.MeasureTheory.ConditionalAverage
import Mathlib.Tactic

/-! Explicit component-bound harmonic splitting data on actual original balls.
This internal predicate does not identify the source's unspecified vector norm. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Harmonic splitting data using a bound for each actual scalar gradient.
The original ball has positive finite volume. Extended nonnegative integrals
prevent nonintegrability from satisfying the error conditions by totalization.
This is an explicit internal variant, not a choice of the paper's vector norm. -/
structure IsComponentSplittingOnBall (g : SmoothRiemannianMetric I M)
    {k : ℕ} (u : Fin k → M → ℝ) (o : M) (r ε : ℝ) : Prop where
  /-- The observation radius is positive. -/
  radius_pos : 0 < r
  /-- The target tolerance is positive. -/
  tolerance_pos : 0 < ε
  /-- The actual original volume does not vanish. -/
  mass_ne_zero : riemannianVolumeMeasure I M g (riemannianBallOf g o r) ≠ 0
  /-- The actual original volume is finite. -/
  mass_ne_top : riemannianVolumeMeasure I M g (riemannianBallOf g o r) ≠ ⊤
  /-- Each original coordinate is smooth on the original ball. -/
  smooth : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) (riemannianBallOf g o r)
  /-- Each coordinate solves the actual Levi-Civita harmonic equation. -/
  harmonic : ∀ a x, x ∈ riemannianBallOf g o r →
    laplacian (LeviCivita g) g (u a) x = 0
  /-- The pointwise gradient bound is componentwise. -/
  gradient : ∀ a x, x ∈ riemannianBallOf g o r →
    Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ 1 + ε
  /-- Actual normalized squared Gram errors are small. -/
  gram : ∀ a b,
    (∫⁻ x, ENNReal.ofReal ((g.inner x (gradFun g (u a) x) (gradFun g (u b) x) -
      if a = b then 1 else 0) ^ 2)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]) < ENNReal.ofReal (ε ^ 2)
  /-- Actual normalized Hessian energy includes its radius-squared factor. -/
  hessian : ∀ a, ENNReal.ofReal (r ^ 2) *
    (∫⁻ x, ENNReal.ofReal (normSq0S g x 2 (hessTensorAt g (u a) x))
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]) < ENNReal.ofReal (ε ^ 2)

/-- Increasing a positive tolerance preserves all actual splitting data. -/
theorem IsComponentSplittingOnBall.mono
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {o : M} {r δ ε : ℝ} (h : IsComponentSplittingOnBall g u o r δ) (hδε : δ ≤ ε) :
    IsComponentSplittingOnBall g u o r ε := by
  have hε : 0 < ε := h.tolerance_pos.trans_le hδε
  have hs : ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal (ε ^ 2) :=
    ENNReal.ofReal_le_ofReal ((sq_le_sq₀ h.tolerance_pos.le hε.le).2 hδε)
  exact ⟨h.radius_pos, hε, h.mass_ne_zero, h.mass_ne_top, h.smooth, h.harmonic,
    fun a x hx => (h.gradient a x hx).trans (by linarith),
    fun a b => (h.gram a b).trans_le hs, fun a => (h.hessian a).trans_le hs⟩

/-- A smaller actual ball inherits the explicit harmonic splitting data with
the loss given by its relative mass. No normalization or integrability is assumed
beyond the stated positive finite ball masses and original splitting data. -/
theorem IsComponentSplittingOnBall.of_subset_of_mass_le
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {o x : M} {r R δ ε D : ℝ} (h : IsComponentSplittingOnBall g u o R δ)
    (hr : 0 < r) (hrR : r ≤ R) (hε : 0 < ε) (hδε : δ ≤ ε) (hD : 0 ≤ D)
    (hsmall : D * δ ^ 2 < ε ^ 2)
    (hsub : riemannianBallOf g x r ⊆ riemannianBallOf g o R)
    (hm0 : riemannianVolumeMeasure I M g (riemannianBallOf g x r) ≠ 0)
    (hmfin : riemannianVolumeMeasure I M g (riemannianBallOf g x r) ≠ ⊤)
    (hmass : riemannianVolumeMeasure I M g (riemannianBallOf g o R) ≤
      ENNReal.ofReal D * riemannianVolumeMeasure I M g (riemannianBallOf g x r)) :
    IsComponentSplittingOnBall g u x r ε := by
  have htransfer (F : M → ℝ≥0∞) :
      (∫⁻ y, F y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x r]) ≤
      ENNReal.ofReal D *
        ∫⁻ y, F y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R] :=
    ProbabilityTheory.lintegral_cond_le_of_mass_le hsub hm0 hmfin h.mass_ne_top hmass F le_rfl
  have htarget : ENNReal.ofReal D * ENNReal.ofReal (δ ^ 2) < ENNReal.ofReal (ε ^ 2) := by
    rw [← ENNReal.ofReal_mul hD]
    exact (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).2 hsmall
  refine ⟨hr, hε, hm0, hmfin, fun a => (h.smooth a).mono hsub,
    fun a y hy => h.harmonic a y (hsub hy),
    fun a y hy => (h.gradient a y (hsub hy)).trans (by linarith), ?_, ?_⟩
  · intro a b
    exact (htransfer _).trans_lt
      ((mul_le_mul' le_rfl (h.gram a b).le).trans_lt htarget)
  · intro a
    have hrad : ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal (R ^ 2) :=
      ENNReal.ofReal_le_ofReal (by nlinarith [h.radius_pos])
    calc
      _ ≤ ENNReal.ofReal (R ^ 2) *
          (ENNReal.ofReal D *
            ∫⁻ y, ENNReal.ofReal (normSq0S g y 2 (hessTensorAt g (u a) y))
              ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]) :=
        mul_le_mul' hrad (htransfer _)
      _ = ENNReal.ofReal D * (ENNReal.ofReal (R ^ 2) *
          ∫⁻ y, ENNReal.ofReal (normSq0S g y 2 (hessTensorAt g (u a) y))
            ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o R]) := mul_left_comm _ _ _
      _ ≤ ENNReal.ofReal D * ENNReal.ofReal (δ ^ 2) :=
        mul_le_mul' le_rfl (h.hessian a).le
      _ < _ := htarget
end DifferentialGeometry
