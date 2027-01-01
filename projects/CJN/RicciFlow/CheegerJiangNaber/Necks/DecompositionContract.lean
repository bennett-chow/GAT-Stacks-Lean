/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.StructureContract
import RicciFlow.Geometry.Metric.GHSimilarity

/-! Open neck-decomposition contract (Theorem 2.12). Scaling is by actual distance
rescaling, and the displayed sets must come from an actual geometric neck.
The uniform local noncollapse parameter is explicit: transferring the original
unit-ball lower bound to recentered and rescaled neck balls is a proof obligation.
-/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal
universe u

namespace CheegerJiangNaber
variable {X : Type u} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A neck and its zero-radius centers in the original distance units. No
arbitrary pair of sets can satisfy this without the geometric witness. -/
def IsScaledNeckWithCenters (n k : ℕ) (v : ℝ) (δ : ℝ≥0) (η : ℝ)
    (x : X) (R : ℝ≥0) (N C₀ : Set X) : Prop :=
  ∃ hR : 0 < R,
    let c : Ioi (0 : ℝ) := ⟨(R : ℝ)⁻¹, inv_pos.mpr (by exact_mod_cast hR)⟩
    let Y := RescaledSpace c X
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    ∃ D : NeckRegion n k v δ η (RescaledSpace.ofOriginal c x),
      N = RescaledSpace.ofOriginal c ⁻¹' D.geometry.region ∧
      C₀ = RescaledSpace.ofOriginal c ⁻¹'
        zeroRadiusCenters D.geometry.centers D.geometry.radius

/-- All seven conclusions of the decomposition, with the last conclusion
parametrized by thresholds shared by all input spaces. The same singular
remainder captures every eligible tolerance. -/
def HasNeckDecomposition (n k : ℕ) (v₀ : ℝ) (δ : ℝ≥0) (η C : ℝ) (p : X)
    (η₀ : ℝ → ℝ) (δ₁ : ℝ → ℝ → ℝ≥0) : Prop :=
  ∃ (A B : Type u) (_ : Countable A) (_ : Countable B)
    (xₐ : A → X) (rₐ : A → ℝ≥0) (Nₐ C₀ₐ : A → Set X)
    (xᵦ : B → X) (rᵦ : B → ℝ≥0) (S T : Set X),
    (∀ a, IsScaledNeckWithCenters n k v₀ δ η (xₐ a) (rₐ a) (Nₐ a) (C₀ₐ a)) ∧
    (∀ b, 0 < rᵦ b ∧ IsQuantitativelySymmetric (k + 1) (2 * η) (2 * rᵦ b) (xᵦ b)) ∧
    ball p 1 ⊆ (⋃ a, Nₐ a ∩ ball (xₐ a) (rₐ a)) ∪ (⋃ b, ball (xᵦ b) (rᵦ b)) ∪ S ∧
    S ⊆ (⋃ a, C₀ₐ a ∩ ball (xₐ a) (rₐ a)) ∪ T ∧
    (∑' a, (rₐ a : ℝ≥0∞) ^ k) + (∑' b, (rᵦ b : ℝ≥0∞) ^ k) +
        μH[(k : ℝ)] S ≤ ENNReal.ofReal C ∧
    μH[(k : ℝ)] T = 0 ∧ CountablyRectifiable k S ∧
    (∀ ε : ℝ, 0 < ε → η ≤ η₀ ε → δ ≤ δ₁ η ε →
      localQuantitativeStratum k ε 0 1 p ⊆ S)

/-- Open Theorem 2.12. All threshold functions and the local noncollapse lower
bound precede the target space. `C` may depend on δ and η, but not the space or
stratum rank. The local noncollapse transfer and the source's scaling convention
remain explicitly identified correspondence obligations. -/
def NeckDecomposition (n : ℕ) (v : ℝ) : Prop :=
  ∃ v₀ : ℝ, 0 < v₀ ∧ ∃ (η₀ : ℝ → ℝ) (δ₀ : ℝ → ℝ≥0) (δ₁ : ℝ → ℝ → ℝ≥0),
    (∀ ε : ℝ, 0 < ε → 0 < η₀ ε) ∧
    (∀ η : ℝ, 0 < η → 0 < δ₀ η ∧ δ₀ η ≤ 1) ∧
    (∀ η ε : ℝ, 0 < η → 0 < ε → 0 < δ₁ η ε) ∧
    ∀ η : ℝ, 0 < η → ∀ δ : ℝ≥0, 0 < δ → δ ≤ δ₀ η →
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, k ≤ n →
    ∀ (X : Type u) (_ : MetricSpace X) (_ : ProperSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (p : X),
      IsNoncollapsedRicciLimit n v p → HasNeckDecomposition n k v₀ δ η C p η₀ δ₁

end CheegerJiangNaber
