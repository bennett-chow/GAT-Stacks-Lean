/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Matrix.Determinant
import RicciFlow.Geometry.Flow.RicciFlow.NativeBallAtlas

/-! # Uniform propagation through a finite cover -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- A bound along each overlapping pair of charts gives one
bound between all charts for every admissible array. -/
def nativeFixedOverlapContract : Prop :=
  ∀ {M : Type*} [TopologicalSpace M] [PreconnectedSpace M] {N : ℕ}
    (U : Fin N → Set M), (∀ i, IsOpen (U i)) → (∀ i, (U i).Nonempty) →
    (∀ x, ∃ i, x ∈ U i) →
    ∀ R : (Fin N → ℝ) → Prop, (∀ a, R a → ∀ i, 0 ≤ a i) →
    (∀ i j, (U i ∩ U j).Nonempty →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ a, R a → a j ≤ C * a i) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, R a → ∀ i j, a j ≤ C * a i

/-- The charts reached with some finite constant and the remaining
charts cannot give a separation. Take a uniform constant only afterwards. -/
theorem native_fixed_overlap : nativeFixedOverlapContract := by
  classical
  intro M _ _ N U hu hn hc R hpos hlocal
  have hp (i j : Fin N) : ∀ᶠ C : ℝ in atTop, ∀ a, R a → a j ≤ C * a i := by
    let P (k : Fin N) := ∃ C : ℝ, 0 ≤ C ∧ ∀ a, R a → a k ≤ C * a i
    have hi : P i := ⟨1, zero_le_one, fun _ _ => by simp⟩
    have step (k l : Fin N) (hk : P k) (h : (U k ∩ U l).Nonempty) : P l := by
      obtain ⟨C, hC, h₁⟩ := hk
      obtain ⟨D, hD, h₂⟩ := hlocal k l h
      refine ⟨D * C, mul_nonneg hD hC, fun a ha => ?_⟩
      rw [mul_assoc]
      exact (h₂ a ha).trans (mul_le_mul_of_nonneg_left (h₁ a ha) hD)
    have hj : P j := by
      by_contra h
      let V := ⋃ k, ⋃ (_ : P k), U k
      let W := ⋃ k, ⋃ (_ : ¬P k), U k
      have hv : IsOpen V := isOpen_iUnion fun k => isOpen_iUnion fun _ => hu k
      have hw : IsOpen W := isOpen_iUnion fun k => isOpen_iUnion fun _ => hu k
      have hcover : univ ⊆ V ∪ W := by
        intro x _
        obtain ⟨k, hx⟩ := hc x
        by_cases hk : P k
        · exact Or.inl (mem_iUnion₂.mpr ⟨k, hk, hx⟩)
        · exact Or.inr (mem_iUnion₂.mpr ⟨k, hk, hx⟩)
      obtain ⟨x, hx⟩ := hn i
      obtain ⟨y, hy⟩ := hn j
      obtain ⟨z, _, hz, hz'⟩ := isPreconnected_univ V W hv hw hcover
        ⟨x, mem_univ _, mem_iUnion₂.mpr ⟨i, hi, hx⟩⟩
        ⟨y, mem_univ _, mem_iUnion₂.mpr ⟨j, h, hy⟩⟩
      obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.mp hz
      obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.mp hz'
      exact hl (step k l hk ⟨z, hzk, hzl⟩)
    obtain ⟨C, _, hC⟩ := hj
    filter_upwards [eventually_ge_atTop C] with D hD a ha
    exact (hC a ha).trans (mul_le_mul_of_nonneg_right hD (hpos a ha i))
  obtain ⟨C, hC, h⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (eventually_all.mpr fun i => eventually_all.mpr (hp i))).exists
  exact ⟨C, hC, fun a ha i j => h i j a ha⟩

end DifferentialGeometry.PDE.RicciFlow
end
