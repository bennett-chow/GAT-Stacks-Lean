/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Connection.TensorNabla.ExteriorPower
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.InnerProductSpace.ExteriorDerivativeBound
import Mathlib.Algebra.Order.Chebyshev

/-! First derivative and energy bounds for the actual induced exterior connection. -/
noncomputable section
open scoped BigOperators Bundle Manifold ContDiff

namespace CovariantDerivative
open Bundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- The actual induced derivative is bounded by the original section derivatives. -/
theorem norm_exteriorPower_ιMulti_le (cov : CovariantDerivative I F V) (k : ℕ)
    (Y : Fin k → ∀ x, V x) {x : M}
    (hY : ∀ i, MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => (⟨y, Y i y⟩ : TotalSpace F V)) x) (X : TangentSpace I x)
    {L : ℝ} (hL : ∀ i, ‖Y i x‖ ≤ L) :
    letI : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
    letI := Bundle.ExteriorPower.totalSpaceTopology F V k
    letI := Bundle.ExteriorPower.fiberBundle F V k
    letI := Bundle.ExteriorPower.vector_bundle F V k
    ‖cov.exteriorPower k (fun y => _root_.exteriorPower.ιMulti ℝ k (fun i => Y i y)) x X‖ ≤
      L ^ (k - 1) * ∑ i, ‖cov (Y i) x X‖ := by
  let : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  let := Bundle.ExteriorPower.totalSpaceTopology F V k
  let := Bundle.ExteriorPower.fiberBundle F V k
  let := Bundle.ExteriorPower.vector_bundle F V k
  rw [exteriorPower_ιMulti cov k Y hY X]
  calc
    _ ≤ ∑ i, ‖_root_.exteriorPower.ιMulti ℝ k
        (Function.update (fun j => Y j x) i (cov (Y i) x X))‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖cov (Y i) x X‖ * L ^ (k - 1) :=
      Finset.sum_le_sum fun i _ =>
        _root_.exteriorPower.norm_ιMulti_update_le (fun j => Y j x) hL i _
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

/-- The squared actual exterior derivative is controlled by the sum of derivative energies. -/
theorem norm_exteriorPower_ιMulti_sq_le (cov : CovariantDerivative I F V) (k : ℕ)
    (Y : Fin k → ∀ x, V x) {x : M}
    (hY : ∀ i, MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => (⟨y, Y i y⟩ : TotalSpace F V)) x) (X : TangentSpace I x)
    {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ i, ‖Y i x‖ ≤ L) :
    letI : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
    letI := Bundle.ExteriorPower.totalSpaceTopology F V k
    letI := Bundle.ExteriorPower.fiberBundle F V k
    letI := Bundle.ExteriorPower.vector_bundle F V k
    ‖cov.exteriorPower k (fun y => _root_.exteriorPower.ιMulti ℝ k (fun i => Y i y)) x X‖ ^ 2 ≤
      L ^ (2 * (k - 1)) * (k : ℝ) * ∑ i, ‖cov (Y i) x X‖ ^ 2 := by
  let : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  let := Bundle.ExteriorPower.totalSpaceTopology F V k
  let := Bundle.ExteriorPower.fiberBundle F V k
  let := Bundle.ExteriorPower.vector_bundle F V k
  have hh := norm_exteriorPower_ιMulti_le cov k Y hY X hL
  have hs := sq_sum_le_card_mul_sum_sq (α := ℝ)
    (s := Finset.univ) (f := fun i => ‖cov (Y i) x X‖)
  simp only [Finset.card_univ, Fintype.card_fin] at hs
  calc
    _ ≤ (L ^ (k - 1) * ∑ i, ‖cov (Y i) x X‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (pow_nonneg hL0 _)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _))).mpr hh
    _ = (L ^ (k - 1)) ^ 2 * (∑ i, ‖cov (Y i) x X‖) ^ 2 := mul_pow _ _ _
    _ ≤ (L ^ (k - 1)) ^ 2 * ((k : ℝ) * ∑ i, ‖cov (Y i) x X‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = _ := by rw [← pow_mul, Nat.mul_comm (k - 1) 2, mul_assoc]
end CovariantDerivative
