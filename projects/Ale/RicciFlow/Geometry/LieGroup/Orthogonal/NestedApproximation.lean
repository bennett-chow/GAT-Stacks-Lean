/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.NestedApproximation
import RicciFlow.Analysis.Matrix.OrthogonalCompact
import RicciFlow.Geometry.LieGroup.Orthogonal.Matrix

/-! # Dimension-uniform approximate stabilization of nested rotations

Compactness is used once in the fixed orthogonal matrix group. Isometric
coordinates transport the same index bound to every model inner-product space.
The actual operator norm is retained, with no Frobenius conversion loss.
-/

noncomputable section
open Set
open scoped Matrix.Norms.L2Operator
namespace LinearIsometryEquiv
universe u

/-- A fixed index bound from the compact orthogonal matrix group. The value
has only dimension and accuracy as parameters, independent of model spaces,
manifolds, metrics, and their universes. Nonpositive accuracies are assigned `1`. -/
def nestedApproximationCount (n : ℕ) (ε : ℝ) : ℕ :=
  if hε : 0 < ε then
    Classical.choose (IsCompact.exists_uniform_nested_approximation
      (isCompact_univ : IsCompact (univ : Set (Matrix.orthogonalGroup (Fin n) ℝ))) hε)
  else 1

/-- The fixed dimension-and-accuracy index bound is positive. -/
theorem nestedApproximationCount_pos (n : ℕ) (ε : ℝ) :
    0 < nestedApproximationCount n ε := by
  by_cases hε : 0 < ε
  · simpa only [nestedApproximationCount, dite_eq_left hε] using
      (Classical.choose_spec (IsCompact.exists_uniform_nested_approximation
        (isCompact_univ : IsCompact (univ : Set (Matrix.orthogonalGroup (Fin n) ℝ))) hε)).1
  · simp only [nestedApproximationCount, dite_eq_right hε, Nat.zero_lt_one]

/-- The same fixed dimension-and-accuracy bound works for every model space
and nested family, with the actual operator norm in that space. -/
theorem nested_opNorm_approximation (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (S : ℕ → Set (E ≃ₗᵢ[ℝ] E)) (hS : Monotone S) :
    ∃ i < nestedApproximationCount n ε, ∀ A ∈ S (i + 1), ∃ B ∈ S i,
      ‖A.toContinuousLinearEquiv.toContinuousLinearMap -
        B.toContinuousLinearEquiv.toContinuousLinearMap‖ < ε := by
  have happrox := (Classical.choose_spec (IsCompact.exists_uniform_nested_approximation
    (isCompact_univ : IsCompact (univ : Set (Matrix.orthogonalGroup (Fin n) ℝ))) hε)).2
  let T : (E ≃ₗᵢ[ℝ] E) →
      (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun A => (e.symm.trans A).trans e
  let F : (E ≃ₗᵢ[ℝ] E) → Matrix.orthogonalGroup (Fin n) ℝ :=
    fun A => Matrix.orthogonalLinearIsometryEquiv.symm (T A)
  obtain ⟨i, hi, hnear⟩ := happrox (fun j => F '' S j)
    (fun j k hjk => image_mono (hS hjk)) (fun _ => subset_univ _)
  refine ⟨i, ?_, ?_⟩
  · simpa only [nestedApproximationCount, dite_eq_left hε] using hi
  intro A hA
  obtain ⟨C, ⟨B, hB, rfl⟩, hdist⟩ := hnear (F A) (mem_image_of_mem F hA)
  refine ⟨B, hB, ?_⟩
  have hcoords (L : E ≃ₗᵢ[ℝ] E) :
      (T L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (F L : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← Matrix.orthogonalLinearIsometryEquiv_toCLM]
    exact congrArg (fun Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) =>
      (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
      (Matrix.orthogonalLinearIsometryEquiv.apply_symm_apply (T L)).symm
  have hm : ‖(T A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) -
      (T B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ < ε := by
    rw [hcoords, hcoords, ← _root_.map_sub, ← Matrix.cstar_norm_def]
    change dist (F A : Matrix (Fin n) (Fin n) ℝ) (F B : Matrix (Fin n) (Fin n) ℝ) < ε at hdist
    simpa only [dist_eq_norm] using hdist
  refine lt_of_le_of_lt ?_ hm
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have hh := ((T A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) -
    (T B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))).le_opNorm (e v)
  change ‖e (A (e.symm (e v))) - e (B (e.symm (e v)))‖ ≤ _ at hh
  rw [e.symm_apply_apply, ← map_sub, e.norm_map, e.norm_map] at hh
  exact hh

end LinearIsometryEquiv
