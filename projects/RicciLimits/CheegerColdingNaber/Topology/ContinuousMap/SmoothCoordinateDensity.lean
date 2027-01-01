/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smooth coordinate tests are dense when the coordinate map separates points. -/
noncomputable section
open Set
open scoped ContDiff
namespace ContinuousMap

/-- An injective continuous Euclidean coordinate map on a compact space makes
smooth functions of its coordinates uniformly dense in all continuous tests. -/
theorem denseRange_smooth_coordinate_weights
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] {k : ℕ}
    (F : C(Z, EuclideanSpace ℝ (Fin k))) (hF : Function.Injective F) :
    DenseRange (fun ψ : {ψ : EuclideanSpace ℝ (Fin k) → ℝ // ContDiff ℝ ∞ ψ} =>
      (⟨ψ.1 ∘ F, ψ.2.continuous.comp F.continuous⟩ : C(Z, ℝ))) := by
  classical
  let A : Subalgebra ℝ C(Z, ℝ) :=
    { carrier := {T | ∃ ψ : EuclideanSpace ℝ (Fin k) → ℝ,
        ContDiff ℝ ∞ ψ ∧ ∀ z, T z = ψ (F z)}
      mul_mem' := by
        rintro T S ⟨ψ, hψ, hT⟩ ⟨φ, hφ, hS⟩
        exact ⟨fun x => ψ x * φ x, hψ.mul hφ, fun z => by simp only [mul_apply, hT, hS]⟩
      add_mem' := by
        rintro T S ⟨ψ, hψ, hT⟩ ⟨φ, hφ, hS⟩
        exact ⟨fun x => ψ x + φ x, hψ.add hφ, fun z => by simp only [add_apply, hT, hS]⟩
      algebraMap_mem' := fun r => ⟨fun _ => r, contDiff_const, fun _ => rfl⟩ }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hcoord : ∃ α, F x α ≠ F y α := by
      by_contra! hh
      apply hxy
      apply hF
      ext α
      exact hh α
    obtain ⟨α, hα⟩ := hcoord
    let T : C(Z, ℝ) := ⟨fun z => F z α,
      (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).continuous.comp F.continuous⟩
    refine ⟨T, ⟨T, ?_, rfl⟩, hα⟩
    exact ⟨fun x => x α, (EuclideanSpace.proj α :
      EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).contDiff, fun _ => rfl⟩
  intro T
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨S, hS⟩ := exists_mem_subalgebra_near_continuousMap_of_separatesPoints A hsep T ε hε
  obtain ⟨ψ, hψ, hrep⟩ := S.property
  refine ⟨⟨ψ ∘ F, hψ.continuous.comp F.continuous⟩, ⟨⟨ψ, hψ⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have heq : (⟨ψ ∘ F, hψ.continuous.comp F.continuous⟩ : C(Z, ℝ)) = S := by
    ext z
    exact (hrep z).symm
  rw [heq, norm_sub_rev]
  exact hS
end ContinuousMap
