/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
import Mathlib.Probability.ConditionalProbability

/-!
# Componentwise harmonic splitting on a Riemannian ball

The last step in the proof of Theorem 1.32 (Annals 182, p. 1133) verifies the
pointwise bound for the last scalar component after the previous components
have been treated. This is the componentwise reading of Definition 1.20.
-/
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
    fun a x hx => (h.gradient a x hx).trans (add_le_add_right hδε 1),
    fun a b => (h.gram a b).trans_le hs, fun a => (h.hessian a).trans_le hs⟩

/-- Selecting distinct coordinates preserves the splitting tolerance and the ball. -/
theorem IsComponentSplittingOnBall.reindex {g : SmoothRiemannianMetric I M}
    {k m : ℕ} {u : Fin k → M → ℝ} {o : M} {r ε : ℝ}
    (h : IsComponentSplittingOnBall g u o r ε) (e : Fin m ↪ Fin k) :
    IsComponentSplittingOnBall g (u ∘ e) o r ε := by
  refine ⟨h.radius_pos, h.tolerance_pos, h.mass_ne_zero, h.mass_ne_top,
    fun a => h.smooth (e a), fun a => h.harmonic (e a), fun a => h.gradient (e a),
    ?_, fun a => h.hessian (e a)⟩
  intro a b
  simpa only [Function.comp_apply, EmbeddingLike.apply_eq_iff_eq] using h.gram (e a) (e b)

end DifferentialGeometry
