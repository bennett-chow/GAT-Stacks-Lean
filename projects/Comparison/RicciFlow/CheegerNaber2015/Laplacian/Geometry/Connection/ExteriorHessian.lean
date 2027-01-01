/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Connection.ExteriorSecondDerivative

/-! The actual covariant Hessian of an exterior product. -/
noncomputable section
open Bundle
open scoped BigOperators Bundle Manifold ContDiff
namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- The actual exterior Hessian has one Hessian in each slot and ordered mixed terms. -/
theorem exteriorPower_hessian_ιMulti
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    (base : CovariantDerivative I E (TangentSpace I : M → Type _))
    (k : ℕ) (Y : Fin k → ∀ x, V x)
    (x : M) (hY : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% (Y i)) x)
    (X Z : TangentSpace I x) :
    letI : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
    letI := Bundle.ExteriorPower.totalSpaceTopology F V k
    letI := Bundle.ExteriorPower.fiberBundle F V k
    letI := Bundle.ExteriorPower.vector_bundle F V k
    (cov.exteriorPower k).hessian base
      (fun y => _root_.exteriorPower.ιMulti ℝ k (fun i => Y i y)) x X Z =
      (∑ a, _root_.exteriorPower.ιMulti ℝ k
        (Function.update (fun i => Y i x) a (cov.hessian base (Y a) x X Z))) +
      ∑ a, ∑ b ∈ Finset.univ.erase a, _root_.exteriorPower.ιMulti ℝ k
        (Function.update (Function.update (fun i => Y i x) a (cov (Y a) x Z))
          b (cov (Y b) x X)) := by
  classical
  let : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  let := Bundle.ExteriorPower.totalSpaceTopology F V k
  let := Bundle.ExteriorPower.fiberBundle F V k
  let := Bundle.ExteriorPower.vector_bundle F V k
  let := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V k
  let := hcov
  have hW := Bundle.ExteriorPower.contMDiffAt_ιMulti F V k 2 Y hY
  obtain ⟨A, hA⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x Z
  rw [← hA]
  rw [hessian_apply_of_contMDiffAt (cov.exteriorPower k)
    (exteriorPower_contMDiff cov k) base hW A.mdifferentiableAt X]
  rw [exteriorPower_iterated_ιMulti cov hcov k Y hY A A.mdifferentiableAt X,
    exteriorPower_ιMulti cov k Y (fun i => (hY i).mdifferentiableAt (by norm_num))]
  have he (a : Fin k) := hessian_apply_of_contMDiffAt cov hcov base
    (hY a) A.mdifferentiableAt X
  simp_rw [he, AlternatingMap.map_update_sub]
  rw [Finset.sum_sub_distrib]
  abel
end CovariantDerivative
