/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.Energies
import RicciFlow.CheegerJiangNaber.Splitting.Basic

/-! Elaborated output predicates for sharp Poisson regularization and sharp
splitting. These structures are propositions, not asserted existence theorems. -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The five outputs of Theorem 6.3, with positive finite averaging volume.
The error budget is supplied by the actual entropy drop in its open contract. -/
structure IsSharpPoissonRegularization (g : SmoothRiemannianMetric I M) (n : ℕ)
    (δ ε C r : ℝ) (x : M) (e : ℝ≥0∞) (h : M → ℝ) : Prop where
  radius_pos : 0 < r
  mass_ne_zero : riemannianVolumeMeasure I M g (riemannianBallOf g x (2 * r)) ≠ 0
  mass_ne_top : riemannianVolumeMeasure I M g (riemannianBallOf g x (2 * r)) ≠ ⊤
  smooth : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h (riemannianBallOf g x (2 * r))
  poisson : ∀ y ∈ riemannianBallOf g x (2 * r),
    laplacian (LeviCivita g) g h y = 2 * n
  hessian : (∫⁻ y, ENNReal.ofReal (sharpPoissonEnergy g n δ h y)
    ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x (2 * r)]) ≤ ENNReal.ofReal C * e
  radial : (∫⁻ y, ENNReal.ofReal ((normGradSqFun g h y - 4 * h y) ^ 2)
    ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x (2 * r)]) ≤
      ENNReal.ofReal (C * r ^ 4) * e
  gradient : ∀ y ∈ riemannianBallOf g x (2 * r), Real.sqrt (normGradSqFun g h y) ≤ C * r
  approximation : ∀ y ∈ riemannianBallOf g x (2 * r),
    |h y - (riemannianEDistOf g x y).toReal ^ 2| ≤ ε * r ^ 2

/-- Proposition 6.4 keeps both its linear full-energy bound and its squared
Gram-error bound. The splitting predicate includes the joint differential bound. -/
structure IsSharpSplittingOnBall (g : SmoothRiemannianMetric I M) (n : ℕ)
    {k : ℕ} (u : Fin k → M → ℝ) (x : M) (r δ ε C : ℝ) (e : ℝ≥0∞) : Prop where
  splitting : IsHarmonicSplittingOnBall g u x (8 * r) ε
  energy : ENNReal.ofReal (r ^ 2) *
    (∫⁻ y, ENNReal.ofReal (sharpSplittingEnergy g n δ u y)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x (8 * r)]) ≤ ENNReal.ofReal C * e
  gram_squared : ∀ a b,
    (∫⁻ y, ENNReal.ofReal ((g.inner y (gradFun g (u a) y) (gradFun g (u b) y) -
      if a = b then 1 else 0) ^ 2)
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g x (8 * r)]) ≤ ENNReal.ofReal C * e

end CheegerJiangNaber
