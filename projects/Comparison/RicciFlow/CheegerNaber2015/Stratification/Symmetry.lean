/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.Product
import RicciFlow.CheegerNaber2015.AlmostSplitting.GromovHausdorffSplitting

/-! Definitions 2.4, 7.1 and 7.2, with the vertex specified only in the finite-scale test. -/

noncomputable section

open Set GromovHausdorff
open scoped NNReal

universe u

namespace Metric

/-- An unpointed metric space which splits as Euclidean axes times a compact-link cone. -/
def IsKSymmetric (k : ℕ) (X : Type u) [MetricSpace X] : Prop :=
  ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompactSpace Z), Nonempty (X ≃ᵢ SplitCone k Z)

/-- The classical stratum (2.5). Tangents are subsequential pointed rescaling limits. -/
def singularStratum (k : ℕ) (X : Type u) [MetricSpace X] : Set X :=
  {x | ¬ ∃ (Y : Type u) (_ : MetricSpace Y) (y : Y), IsTangentCone x y ∧ IsKSymmetric (k + 1) Y}

/-- Equation (7.1) on closed balls with their ambient distances. -/
def IsQuantitativelySymmetric {X : Type u} [MetricSpace X] [ProperSpace X]
    (k : ℕ) (ε : ℝ) (r : ℝ≥0) (x : X) : Prop :=
  ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompactSpace Z),
    ghDistClosedBalls x (SplitCone.vertex : SplitCone k Z) r < ε * (r : ℝ)

/-- Equation (7.3), with both ends of the observation interval included. -/
def quantitativeStratum (k : ℕ) (ε : ℝ) (r : ℝ≥0) (X : Type u)
    [MetricSpace X] [ProperSpace X] : Set X :=
  {x | ∀ s ∈ Icc r 1, ¬ IsQuantitativelySymmetric (k + 1) ε s x}

theorem isKSymmetric_splitCone (k : ℕ) (Z : Type u) [MetricSpace Z] [CompactSpace Z] :
    IsKSymmetric k (SplitCone k Z) := ⟨Z, inferInstance, inferInstance, ⟨IsometryEquiv.refl _⟩⟩

theorem SplitCone.vertex_notMem_singularStratum (k : ℕ) (Z : Type u)
    [MetricSpace Z] [CompactSpace Z] :
    (SplitCone.vertex : SplitCone (k + 1) Z) ∉ singularStratum k _ := by
  intro h
  exact h ⟨_, inferInstance, SplitCone.vertex, SplitCone.isTangentCone_vertex,
    isKSymmetric_splitCone _ Z⟩

variable {X : Type u} [MetricSpace X] [ProperSpace X]

theorem IsQuantitativelySymmetric.mono {k : ℕ} {ε ε' : ℝ} {r : ℝ≥0} {x : X}
    (h : IsQuantitativelySymmetric k ε r x) (he : ε ≤ ε') : IsQuantitativelySymmetric k ε' r x := by
  obtain ⟨Z, mZ, cZ, h⟩ := h
  exact ⟨Z, mZ, cZ, h.trans_le (mul_le_mul_of_nonneg_right he r.property)⟩

theorem quantitativeStratum_antitone_tolerance (k : ℕ) {ε ε' : ℝ} (he : ε ≤ ε') (r : ℝ≥0) :
    quantitativeStratum k ε' r X ⊆ quantitativeStratum k ε r X :=
  fun _ hx s hs h => hx s hs (h.mono he)

theorem quantitativeStratum_mono_radius (k : ℕ) (ε : ℝ) {r r' : ℝ≥0} (hr : r ≤ r') :
    quantitativeStratum k ε r X ⊆ quantitativeStratum k ε r' X :=
  fun _ hx s hs => hx s ⟨hr.trans hs.1, hs.2⟩

theorem isQuantitativelySymmetric_vertex (k : ℕ) (Z : Type u) [MetricSpace Z] [CompactSpace Z]
    {ε : ℝ} (he : 0 < ε) {r : ℝ≥0} (hr : 0 < r) :
    IsQuantitativelySymmetric k ε r (SplitCone.vertex : SplitCone k Z) := by
  refine ⟨Z, inferInstance, inferInstance, ?_⟩
  simp only [ghDistClosedBalls, ghDist, dist_self]
  exact mul_pos he hr

/-- The scale-selection implication (7.10). It requires epsilon regularity at every
eligible scale and incurs no change of tolerance. -/
theorem radius_sublevel_subset_quantitativeStratum (k : ℕ) (ε : ℝ) (r : ℝ≥0)
    (U : Set X) (ρ : X → ℝ) (hreg : ∀ x ∈ U, ∀ s ∈ Icc (2 * r) 1,
      IsQuantitativelySymmetric (k + 1) ε s x → (r : ℝ) < ρ x) :
    U ∩ {x | ρ x ≤ r} ⊆ quantitativeStratum k ε (2 * r) X ∩ U :=
  fun x hx => ⟨fun s hs h => (not_lt_of_ge hx.2) (hreg x hx.1 s hs h), hx.1⟩

end Metric
