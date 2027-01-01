/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.Conclusions
import RicciFlow.CheegerJiangNaber.SmoothConfigurations
import RicciFlow.CheegerJiangNaber.Entropy.Setup

/-! The open Theorem 6.3 contract. Constants are chosen before the manifold,
scale and center, and one actual entropy setup serves every tested ball. -/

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

/-- The complete 6.3 conclusion for one specified kernel and cutoff. Keeping the
setup as an argument makes compatibility with later estimates an explicit obligation. -/
def SharpPoissonForSetup [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (n : ℕ)
    {p : M} {δ Ccut : ℝ} (A : LocalEntropySetup g p δ Ccut) (Cerror ε C : ℝ) : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ x : M,
  riemannianBallOf g x r ⊆ riemannianBallOf g p 5 →
  IsSmoothQuantitativelySymmetric g hg 0 (δ ^ 2) (Real.toNNReal (r * δ⁻¹)) x →
  ∃ h : M → ℝ, IsSharpPoissonRegularization g n δ ε C r x
    (ENNReal.ofReal |A.entropy n Cerror (r ^ 2) x -
      A.entropy n Cerror (2 * r ^ 2) x|) h

end FixedSetup

/-- Uniform sharp Poisson regularization with all five outputs. Kernel/cutoff
existence is part of the proposed theorem, not assumed as an opaque oracle.
The correction and cutoff constants depend only on the fixed `n,v`. -/
def SharpPoissonRegularizationTheorem (n : ℕ) (v : ℝ) : Prop :=
  ∀ hn : 0 < n, 0 < v →
    letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
    ∃ C : ℝ, 0 < C ∧ ∃ Ccut : ℝ, 0 < Ccut ∧ ∃ Cerror : ℝ, 0 < Cerror ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p : M),
      RicciBoundedBelow g (-((n : ℝ) - 1) * δ ^ 2) →
      (letI : MeasurableSpace M := borel M
       letI : BorelSpace M := ⟨rfl⟩
       v * (δ⁻¹) ^ n < (riemannianVolumeMeasure (𝓡 n) M g).real
         (riemannianBallOf g p δ⁻¹)) →
      ∃ A : LocalEntropySetup g p δ Ccut,
        SharpPoissonForSetup g hg n A Cerror ε C

end CheegerJiangNaber
