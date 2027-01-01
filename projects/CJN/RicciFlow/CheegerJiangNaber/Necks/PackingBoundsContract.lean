/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.Basic
import RicciFlow.CheegerJiangNaber.Splitting.Basic
import RicciFlow.CheegerJiangNaber.SmoothConfigurations

/-! Explicit provisional packing and smooth packing-improvement contracts.
The local upper scale and singular-rank restriction are reviewed proposals,
not silently inferred from the printed ball-containment hypothesis. -/

noncomputable section
open Set Metric MeasureTheory Manifold
open scoped ENNReal NNReal Manifold ContDiff
universe u
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian.BonnetMyers Integral.Measure

/-- The provisional S3 bound on the actual neck packing measure. The constant
is positive, all tested radii are positive, and the corrected local scale
range is explicit. This definition asserts no theorem about a neck. -/
def HasAdmissibleNeckPackingBounds {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}
    (N : NeckGeometry n k δ η p) (B : ℝ) : Prop :=
  0 < B ∧ ∀ (x : N.centers) (r : ℝ≥0),
    0 < r → N.radius x ≤ r → r ≤ 1 → ball (x : X) (2 * (r : ℝ)) ⊆ ball p 2 →
    ENNReal.ofReal (B⁻¹ * (r : ℝ) ^ k) ≤
      neckPackingMeasure k N.centers N.radius (ball (x : X) r) ∧
    neckPackingMeasure k N.centers N.radius (ball (x : X) r) ≤
      ENNReal.ofReal (B * (r : ℝ) ^ k)

/-- Enlarging the provisional constant weakens both actual packing bounds. -/
theorem HasAdmissibleNeckPackingBounds.mono {X : Type*}
    [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X} {N : NeckGeometry n k δ η p}
    {A B : ℝ} (h : HasAdmissibleNeckPackingBounds N A) (hAB : A ≤ B) :
    HasAdmissibleNeckPackingBounds N B := by
  refine ⟨h.1.trans_le hAB, ?_⟩
  intro x r hr hrx hr1 hball
  obtain ⟨hl, hu⟩ := h.2 x r hr hrx hr1 hball
  have hp : 0 ≤ (r : ℝ) ^ k := pow_nonneg r.coe_nonneg k
  exact ⟨(ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (inv_anti₀ h.1 hAB) hp)).trans hl,
    hu.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAB hp))⟩

/-- Proposed singular-rank smooth B-to-A improvement corresponding to
Proposition 9.9. The final constant depends only on dimension. Both input
smallness thresholds may depend on noncollapse, B and the exclusion tolerance,
but are chosen before the manifold, rank, neck, map and induction depth.

The neck uses the canonical complete Riemannian distance, and its chosen
comparison curvature is tied to the same metric's actual Ricci bound. The
splitting domain is B_4, as in S4. No positive floor, coordinate density,
normalizing family, good set or final packing estimate is built into the
hypotheses. Those are proof obligations. The k=n endpoint is separate. -/
def SmoothPackingImprovement (n : ℕ) : Prop :=
  ∀ hn : 0 < n,
    letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simp; omega⟩
    ∃ A : ℝ, 0 < A ∧ ∀ v : ℝ, 0 < v → ∀ B : ℝ, 0 < B → ∀ η : ℝ, 0 < η →
      ∃ δ₀ δ'₀ : ℝ≥0, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 < δ'₀ ∧ δ'₀ ≤ 1 ∧
      ∀ δ δ' : ℝ≥0, 0 < δ → δ ≤ δ₀ → 0 < δ' → δ' ≤ δ'₀ →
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
      ∀ k : ℕ, k < n → ∀ (N : NeckGeometry n k δ η p),
        RicciBoundedBelow g (((n : ℝ) - 1) * N.comparisonCurvature) →
        v < (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p 1) →
        HasAdmissibleNeckPackingBounds N B → ∀ u : Fin k → M → ℝ,
        IsHarmonicSplittingOnBall g u p 4 (δ' : ℝ) → HasAdmissibleNeckPackingBounds N A

/-- Proposed singular-rank smooth neck conclusion for Lemma 9.11. The same
A(n) works at every induction depth. No provisional packing bound, harmonic
map or global positive radius minimum is assumed. Deriving the needed local
positive floors, valid restrictions/rescalings and the uniform induction is
part of proving this proposition. The corrected local scale range is explicit. -/
def SmoothNeckPacking (n : ℕ) : Prop :=
  ∀ hn : 0 < n,
    letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simp; omega⟩
    ∃ A : ℝ, 0 < A ∧ ∀ v : ℝ, 0 < v → ∀ η : ℝ, 0 < η →
      ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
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
      ∀ k : ℕ, k < n → ∀ (N : NeckGeometry n k δ η p),
        RicciBoundedBelow g (((n : ℝ) - 1) * N.comparisonCurvature) →
        v < (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p 1) →
        HasAdmissibleNeckPackingBounds N A


end CheegerJiangNaber
