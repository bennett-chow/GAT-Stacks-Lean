/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.Conclusions
import RicciFlow.CheegerJiangNaber.Entropy.SmoothPinching

/-! A proposed basepoint interpretation of Theorem 6.1, whose printed energy
estimate contains an unbound q. Here q=p is explicit. This is not identified
with the tuple theorem 6.4 or with the literal ambiguous source statement. -/

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian.BonnetMyers Integral.Measure

universe u
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

section FixedSetup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The proposed q=p output, using the narrow entropy window, the same setup
and the source's auxiliary curvature scale ρ. No infimum attainment is assumed. -/
def BasepointSharpSplittingForSetup [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (n : ℕ)
    {p : M} {δ Ccut : ℝ} (A : LocalEntropySetup g p δ Ccut)
    (Cerror ρ α ε C Rfactor : ℝ) : Prop :=
  ∀ k : ℕ, k ≤ n →
  IsSmoothQuantitativelySymmetric g hg k (δ ^ 2) (Real.toNNReal (4 * δ⁻¹)) p →
  ∃ u : Fin k → M → ℝ, IsHarmonicSplittingOnBall g u p 2 ε ∧
    (letI : MeasurableSpace M := borel M
     letI : BorelSpace M := ⟨rfl⟩
     (∫⁻ y, ENNReal.ofReal (sharpSplittingEnergy g n (δ * ρ) u y)
       ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g p 2]) ≤
       ENNReal.ofReal C * A.pinching n Cerror k α 1 Rfactor p)

end FixedSetup

/-- Basepoint sharp splitting with `0<ρ<=1`, the proposed interpretation of the
source's auxiliary radius. C is chosen before epsilon and ρ. The unresolved
entropy observation radius remains a parameter and may affect the constants.
This proposition has no proof and does not assert a resolution of the source typo. -/
def BasepointSharpSplittingTheorem (n : ℕ) (v Rfactor : ℝ) : Prop :=
  ∀ hn : 0 < n, 0 < v → 0 < Rfactor →
    letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
    ∃ Ccut : ℝ, 0 < Ccut ∧ ∃ Cerror : ℝ, 0 < Cerror ∧
      ∀ α : ℝ, 0 < α → ∃ C : ℝ, 0 < C ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p : M),
      RicciBoundedBelow g (-((n : ℝ) - 1) * (δ * ρ) ^ 2) →
      (letI : MeasurableSpace M := borel M
       letI : BorelSpace M := ⟨rfl⟩
       v * (δ⁻¹) ^ n < (riemannianVolumeMeasure (𝓡 n) M g).real
         (riemannianBallOf g p δ⁻¹)) →
      ∃ A : LocalEntropySetup g p δ Ccut,
        BasepointSharpSplittingForSetup g hg n A Cerror ρ α ε C Rfactor

end CheegerJiangNaber
