/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeExhaustionWeights

/-! # A common tail for variable sublevels -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Simultaneously retain all compact inclusions and exhaust the same
open union after the source has been put inside the first level. -/
def nativeSupportedTailContract (O Ω : ℕ → Set X) (W : Set X) : Prop :=
  (∀ j, IsOpen (O j) ∧ IsCompact (Ω j) ∧ O j ⊆ Ω j ∧ Ω j ⊆ O (j + 1)) →
    (⋃ j, O j) = W →
    ∀ K : Set X, IsCompact K → K ⊆ W →
    ∃ N : ℕ, Monotone (fun j : ℕ => O (N + j)) ∧ (⋃ j : ℕ, O (N + j)) = W ∧
      (∀ j : ℕ, K ⊆ O (N + j) ∧ IsCompact (closure (O (N + j))) ∧
        O (N + j) ⊆ Ω (N + j) ∧ Ω (N + j) ⊆ O (N + (j + 1))) ∧
      (∀ x ∈ W, ∀ᶠ j : ℕ in atTop, x ∈ Ω (N + j)) ∧
      ∀ L : Set X, IsCompact L → L ⊆ W → ∀ᶠ j : ℕ in atTop, L ⊆ O (N + j)

/-- First capture the source. All subsequent tests may choose their
own threshold on this same reindexed exhaustion. -/
theorem native_supported_tail (O Ω : ℕ → Set X) (W : Set X) :
    nativeSupportedTailContract O Ω W := by
  intro hs hu K hK hi
  have hm : Monotone O := monotone_nat_of_le_succ fun j =>
    (hs j).2.2.1.trans (hs j).2.2.2
  obtain ⟨N, hN⟩ := IsCompact.elim_directed_cover hK O (fun j => (hs j).1)
    (hi.trans_eq hu.symm) hm.directed_le
  have ht : Monotone (fun j : ℕ => O (N + j)) :=
    fun _ _ h => hm (Nat.add_le_add_left h N)
  have he : (⋃ j : ℕ, O (N + j)) = W := by
    rw [← hu]
    apply Subset.antisymm (iUnion_subset fun j => subset_iUnion O (N + j))
    exact iUnion_subset fun j => (hm (Nat.le_add_left j N)).trans
      (subset_iUnion (fun i => O (N + i)) j)
  have cap (L : Set X) (hc : IsCompact L) (hl : L ⊆ W) :
      ∀ᶠ j : ℕ in atTop, L ⊆ O (N + j) := by
    obtain ⟨n, hn⟩ := IsCompact.elim_directed_cover hc (fun j => O (N + j))
      (fun j => (hs (N + j)).1) (hl.trans_eq he.symm) ht.directed_le
    exact (eventually_ge_atTop n).mono fun _ h => hn.trans (ht h)
  refine ⟨N, ht, he, ?_, ?_, cap⟩
  · intro j
    obtain ⟨_, hc, h₁, h₂⟩ := hs (N + j)
    exact ⟨hN.trans (hm (Nat.le_add_right N j)),
      hc.of_isClosed_subset isClosed_closure (closure_minimal h₁ hc.isClosed),
      h₁, by rwa [← Nat.add_assoc]⟩
  intro x hx
  filter_upwards [cap {x} isCompact_singleton (singleton_subset_iff.mpr hx)] with j hj
  exact (hs (N + j)).2.2.1 (hj (mem_singleton x))

end DifferentialGeometry.PDE.RicciFlow
end
