/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.PoissonContract
import RicciFlow.CheegerJiangNaber.Entropy.Pinching

/-! The open Proposition 6.4 contract. Its tuple entropy window is `r²/2` to
`2r²`, which is deliberately different from Definition 4.23's `r²` to `2r²`. -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian.BonnetMyers Integral.Measure

universe u
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

section FixedSetup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The complete 6.4 conclusion for one specified entropy setup. A proof using
Poisson regularization must use this same setup, not an independently chosen one. -/
def SharpTupleForSetup (g : SmoothRiemannianMetric I M) (n : ℕ)
    {p : M} {δ Ccut : ℝ} (A : LocalEntropySetup g p δ Ccut) (Cerror α ε C : ℝ) : Prop :=
  ∀ k : ℕ, k ≤ n → ∀ r : ℝ, 0 < r → ∀ x : M,
  riemannianBallOf g x r ⊆ riemannianBallOf g p 10 →
  ∀ z : Fin (k + 1) → M, IsSmoothIndependentTupleInBall g k α r r x z →
  entropyTupleCost (A.entropy n Cerror) k (r ^ 2 / 2) (2 * r ^ 2) z < ENNReal.ofReal δ →
  ∃ u : Fin k → M → ℝ, IsSharpSplittingOnBall g n u x r δ ε C
    (entropyTupleCost (A.entropy n Cerror) k (r ^ 2 / 2) (2 * r ^ 2) z)

end FixedSetup

/-- Uniform sharp splitting from independent entropy-pinched vertices. The
rank range `k ≤ n` is the paper's geometric range, made explicit. A single
entropy setup is chosen before the rank, ball and tuple. No existence is proved. -/
def SharpTupleSplittingTheorem (n : ℕ) (v : ℝ) : Prop :=
  0 < n → 0 < v →
    ∃ Ccut : ℝ, 0 < Ccut ∧ ∃ Cerror : ℝ, 0 < Cerror ∧
      ∀ α : ℝ, 0 < α → ∃ C : ℝ, 0 < C ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M), RiemannianMetricComplete g → ∀ p : M,
      RicciBoundedBelow g (-((n : ℝ) - 1) * δ ^ 2) →
      (letI : MeasurableSpace M := borel M
       letI : BorelSpace M := ⟨rfl⟩
       v * (δ⁻¹) ^ n ≤ (riemannianVolumeMeasure (𝓡 n) M g).real
         (riemannianBallOf g p δ⁻¹)) →
      ∃ A : LocalEntropySetup g p δ Ccut,
        SharpTupleForSetup g n A Cerror α ε C

end CheegerJiangNaber
