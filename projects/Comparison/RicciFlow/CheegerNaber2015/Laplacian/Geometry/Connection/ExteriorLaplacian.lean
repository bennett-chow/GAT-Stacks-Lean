/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Connection.ExteriorHessian
import DifferentialGeometry.Geometry.Connection.Laplacian.VectorBundleTrace

/-! The actual rough Laplacian of an exterior product. -/
noncomputable section
open Bundle CovariantDerivative
open scoped BigOperators Bundle Manifold ContDiff
namespace DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- The actual exterior rough Laplacian has one original rough Laplacian per slot,
plus the ordered mixed covariant derivatives with coefficient one. -/
theorem rawBundleConnLap_exteriorPower_ιMulti
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I F V) (hcov : ContMDiffCovariantDerivative cov ∞)
    (k : ℕ) (Y : Fin k → ∀ x, V x)
    (x : M) (hY : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% (Y i)) x)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    letI : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
    letI := Bundle.ExteriorPower.totalSpaceTopology F V k
    letI := Bundle.ExteriorPower.fiberBundle F V k
    letI := Bundle.ExteriorPower.vector_bundle F V k
    rawBundleConnLap g (cov.exteriorPower k)
      (fun y => _root_.exteriorPower.ιMulti ℝ k (fun i => Y i y)) x =
      (∑ a, _root_.exteriorPower.ιMulti ℝ k
        (Function.update (fun i => Y i x) a (rawBundleConnLap g cov (Y a) x))) +
      ∑ j, ∑ a, ∑ b ∈ Finset.univ.erase a, _root_.exteriorPower.ιMulti ℝ k
        (Function.update (Function.update (fun i => Y i x) a (cov (Y a) x (e j)))
          b (cov (Y b) x (e j))) := by
  classical
  let : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  let := Bundle.ExteriorPower.totalSpaceTopology F V k
  let := Bundle.ExteriorPower.fiberBundle F V k
  let := Bundle.ExteriorPower.vector_bundle F V k
  let := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V k
  let := hcov
  have hW := Bundle.ExteriorPower.contMDiffAt_ιMulti F V k 2 Y hY
  rw [rawBundleConnLap_eq_sum_hessian_of_orthonormal_of_contMDiffAt g
    (cov.exteriorPower k) (exteriorPower_contMDiff cov k) hW e he]
  simp_rw [exteriorPower_hessian_ιMulti cov hcov (LeviCivita g) k Y x hY]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [rawBundleConnLap_eq_sum_hessian_of_orthonormal_of_contMDiffAt g cov hcov
    (hY a) e he, AlternatingMap.map_update_sum]
end DifferentialGeometry.Geometry.Connection
