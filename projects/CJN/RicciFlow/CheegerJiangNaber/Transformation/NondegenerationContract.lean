/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.Basic
import RicciFlow.CheegerJiangNaber.Entropy.SmoothPinching
import RicciFlow.CheegerJiangNaber.Transformation.DyadicTotal

/-! An open centered contract for Theorem 8.1. The unspecified observation
radius in entropy pinching is retained as an explicit positive scale factor.
The original map, common entropy setup and unweighted sum remain visible. -/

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

/-- The fixed-setup nondegeneration conclusion for the same original map at
every scale, without choosing a new map or inserting a matrix in the output. -/
def NondegenerationForSetup [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (n : ℕ)
    {p : M} {δ Ccut : ℝ} (A : LocalEntropySetup g p δ Ccut)
    (Cerror η α ε Rfactor : ℝ) : Prop :=
  ∀ k : ℕ, k ≤ n → ∀ u : Fin k → M → ℝ,
    IsHarmonicSplittingOnBall g u p 2 δ →
  ∀ r : ℝ, 0 < r → r ≤ 1 →
  (∀ s : ℝ, r ≤ s → s ≤ 1 →
    IsSmoothQuantitativelySymmetric g hg k (δ ^ 2) (Real.toNNReal (δ⁻¹ * s)) p ∧
    ¬ IsSmoothQuantitativelySymmetric g hg (k + 1) η (Real.toNNReal s) p) →
  dyadicPinchingTotal (fun s => A.pinching n Cerror k α s (Rfactor * s) p) r <
    ENNReal.ofReal δ →
  ∀ s : ℝ, r ≤ s → s ≤ 1 → IsHarmonicSplittingOnBall g u p s ε

end FixedSetup

/-- The centered nondegeneration theorem with explicit entropy observation
factor. It is a family of open contracts until that source omission is resolved.
The threshold is uniform over rank, manifold, map and lower/output scales.
The rank endpoint `k=n` is retained as an explicit additional proof case. -/
def CenteredNondegenerationTheorem (n : ℕ) (v Rfactor : ℝ) : Prop :=
  ∀ hn : 0 < n, 0 < v → 0 < Rfactor →
    letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
    ∃ Ccut : ℝ, 0 < Ccut ∧ ∃ Cerror : ℝ, 0 < Cerror ∧
      ∀ η : ℝ, 0 < η → ∀ α : ℝ, 0 < α → ∀ ε : ℝ, 0 < ε →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p : M),
      RicciBoundedBelow g (-((n : ℝ) - 1) * δ ^ 2) →
      (letI : MeasurableSpace M := borel M
       letI : BorelSpace M := ⟨rfl⟩
       v < (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p 1)) →
      ∃ A : LocalEntropySetup g p δ Ccut,
        NondegenerationForSetup g hg n A Cerror η α ε Rfactor

end CheegerJiangNaber
