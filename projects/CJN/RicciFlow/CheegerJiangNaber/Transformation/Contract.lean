/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.Conclusions
import RicciFlow.CheegerJiangNaber.Entropy.SmoothPinching
import RicciFlow.CheegerJiangNaber.Transformation.DyadicWeights
import Mathlib.Data.Matrix.Mul

/-! A proposed corrected contract for Theorem 7.2. Its threshold is allowed to
depend on epsilon and alpha, as in Proposition 7.15. The omitted observation
radius in Definition 4.23 remains an explicit scale factor. Neither choice is
silently identified with the literal printed theorem. -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian.BonnetMyers Integral.Measure

/-- A matrix acts on the actual coordinate functions. -/
def transformCoordinates {M : Type*} {k : ℕ} (T : Matrix (Fin k) (Fin k) ℝ)
    (u : Fin k → M → ℝ) : Fin k → M → ℝ :=
  fun a y => ∑ b, T a b * u b y

universe u
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

section FixedSetup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The full 7.2 output for a fixed entropy setup and fixed constants. This
predicate carries no proof and no implicit identification of independently chosen data. -/
def TransformationForSetup [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (n : ℕ)
    {p : M} {δ Ccut : ℝ} (A : LocalEntropySetup g p δ Ccut)
    (Cerror η γ α ε C Rfactor : ℝ) : Prop :=
  ∀ k : ℕ, k ≤ n → ∀ u : Fin k → M → ℝ,
    IsHarmonicSplittingOnBall g u p 2 δ →
  ∀ r : ℝ, 0 < r → r ≤ 1 →
  (∀ s : ℝ, r ≤ s → s ≤ δ⁻¹ →
    IsSmoothQuantitativelySymmetric g hg k (δ ^ 2) (Real.toNNReal s) p ∧
    ¬ IsSmoothQuantitativelySymmetric g hg (k + 1) η (Real.toNNReal s) p) →
  ∀ s : ℝ, r ≤ s → s ≤ 1 → ∃ T : Matrix (Fin k) (Fin k) ℝ,
    IsHarmonicSplittingOnBall g (transformCoordinates T u) p s ε ∧
    (letI : MeasurableSpace M := borel M
     letI : BorelSpace M := ⟨rfl⟩
     ENNReal.ofReal (s ^ 2) *
      (∫⁻ y, ENNReal.ofReal (sharpSplittingEnergy g n δ (transformCoordinates T u) y)
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p s]) ≤
      ENNReal.ofReal C * dyadicPinchingSum
        (fun R => A.pinching n Cerror k α R (Rfactor * R) p) γ s + ENNReal.ofReal (C * δ ^ 2))

end FixedSetup

/-- Epsilon-dependent version of the geometric transformation statement.
The proposed threshold follows the parameter list in Proposition 7.15.
`Rfactor` is the unresolved observation-radius factor, so this is a family of open
contracts until its source value is fixed. Constants precede the manifold;
gamma is independent of alpha and epsilon, and C is independent of epsilon.
The explicit rank and radius ranges are the geometric range `k ≤ n, 0 < r ≤ 1`. -/
def EpsilonDependentTransformation (n : ℕ) (v Rfactor : ℝ) : Prop :=
  ∀ hn : 0 < n, 0 < v → 0 < Rfactor →
    letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
    ∃ Ccut : ℝ, 0 < Ccut ∧ ∃ Cerror : ℝ, 0 < Cerror ∧
      ∀ η : ℝ, 0 < η → ∃ γ : ℝ, 0 < γ ∧
      ∀ α : ℝ, 0 < α → ∃ C : ℝ, 0 < C ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p : M),
      RicciBoundedBelow g (-((n : ℝ) - 1) * δ ^ 2) →
      (letI : MeasurableSpace M := borel M
       letI : BorelSpace M := ⟨rfl⟩
       v < (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p 1)) →
      ∃ A : LocalEntropySetup g p δ Ccut,
        TransformationForSetup g hg n A Cerror η γ α ε C Rfactor

end CheegerJiangNaber
