/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.EnergyGoodSet
import RicciFlow.CheegerJiangNaber.Splitting.CoordinateValue
import RicciFlow.CheegerJiangNaber.Entropy.RegularityContract

/-! A proposed full contract for Proposition 9.3, with all five conclusions.
The local splitting tests have the reviewed positive scale range r<=1.
The lower Holder power is 1+epsilon, as in 9.3, rather than the incompatible
1-epsilon in the earlier outline 5.3. These are open propositions, not proofs. -/

noncomputable section
open Set Metric MeasureTheory Manifold
open scoped ENNReal NNReal Manifold ContDiff
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian.BonnetMyers Integral.Measure
universe u

section FixedSetup
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- All five conclusions for a fixed actual entropy setup and the same
original map. The good set is measurable and lies in the source center buffer.
The final lower Holder bound is required on all buffered centers, not merely
on the good set. This predicate assumes none of its own conclusions. -/
def SmoothGoodSetConclusions (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (n k : ℕ) {δ : ℝ≥0} {η : ℝ} {p : M}
    {Ccut : ℝ} (A : LocalEntropySetup g p (δ : ℝ) Ccut) (Cerror ε : ℝ) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    NeckGeometry n k δ η p → (Fin k → M → ℝ) → Set M → Prop :=
  letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  letI : PseudoMetricSpace M := g.toPseudoMetricSpace
  letI : MetricSpace M := .ofT0PseudoMetricSpace M
  letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  fun N u G =>
    G ⊆ N.centers ∩ ball p (15 / 8) ∧ MeasurableSet G ∧
    ENNReal.ofReal (1 - ε) *
      neckPackingMeasure k N.centers N.radius (N.centers ∩ ball p (15 / 8)) ≤
        neckPackingMeasure k N.centers N.radius G ∧
    (∀ x ∈ G, ∀ y ∈ G,
      (1 + ε)⁻¹ * dist x y ≤ dist (coordinateValue u x) (coordinateValue u y) ∧
      dist (coordinateValue u x) (coordinateValue u y) ≤ (1 + ε) * dist x y) ∧
    (∀ x : N.centers, (x : M) ∈ G → ∀ r : ℝ≥0, 0 < r → N.radius x ≤ r → r ≤ 1 →
      ball (x : M) (2 * (r : ℝ)) ⊆ ball p 2 →
        IsHarmonicSplittingOnBall g u (x : M) r ε) ∧
    (∀ x ∈ G, N.admissibleDyadicEnergy (A.entropy n Cerror) x ≤ ENNReal.ofReal ε) ∧
    (∀ x ∈ N.centers ∩ ball p (15 / 8), ∀ y ∈ N.centers ∩ ball p (15 / 8),
      (1 - ε) * (dist x y) ^ (1 + ε) ≤ dist (coordinateValue u x) (coordinateValue u y) ∧
      dist (coordinateValue u x) (coordinateValue u y) ≤ (1 + ε) * dist x y)

end FixedSetup

/-- The full smooth good-set proposition. Constants and thresholds are
uniform over the manifold, neck, rank and map. The neck tolerance threshold
may depend on the chosen splitting tolerance, as in the source. The actual
entropy setup is chosen once for all necks, ranks and original splitting maps
on the same manifold with the fixed basepoint and tolerance.

The same entropy setup must also have actual integrability and joint positive-time
measurability on B_2 up to time two. No small-energy set, entropy budget,
positive floor, splitting family or final
packing estimate is assumed. The inactive and large-radius cases, the rank
endpoint k=n, and the geometric entropy inputs remain proof obligations. -/
def SmoothGoodSetTheorem (n : ℕ) (v : ℝ) : Prop :=
  ∀ hn : 0 < n, 0 < v →
    letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simp; omega⟩
    ∃ Ccut : ℝ, 0 < Ccut ∧ ∃ Cerror : ℝ, 0 < Cerror ∧
    ∀ η : ℝ, 0 < η → ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε →
    ∃ δ'₀ : ℝ≥0, 0 < δ'₀ ∧ δ'₀ ≤ 1 ∧
    ∀ δ' : ℝ≥0, 0 < δ' → δ' ≤ δ'₀ →
    ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧
    ∀ δ : ℝ≥0, 0 < δ → δ ≤ δ₀ →
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
      [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p : M),
      letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
      letI : PseudoMetricSpace M := g.toPseudoMetricSpace
      letI : MetricSpace M := .ofT0PseudoMetricSpace M
      letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      RicciBoundedBelow g (-((n : ℝ) - 1) * (δ : ℝ) ^ 2) →
      v < (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p 1) →
      ∃ A : LocalEntropySetup g p (δ : ℝ) Ccut,
        A.RegularOnBuffer n Cerror 2 2 ∧
        ∀ k : ℕ, k ≤ n → ∀ N : NeckGeometry n k δ η p,
          RicciBoundedBelow g (((n : ℝ) - 1) * N.comparisonCurvature) →
          HasAdmissibleNeckPackingBounds N B →
          ∀ u : Fin k → M → ℝ, IsHarmonicSplittingOnBall g u p 4 (δ' : ℝ) →
            ∃ G : Set M, SmoothGoodSetConclusions g hg n k A Cerror ε N u G

end CheegerJiangNaber
