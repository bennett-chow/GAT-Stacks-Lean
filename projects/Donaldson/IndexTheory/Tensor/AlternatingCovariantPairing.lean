import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricCongr
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem alternatingTensor_cycleRange {k : ℕ}
    (x : M) (α : TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) (i : Fin (k + 1)) :
    Tensor0SSpace.domDomCongr (I := I) α.toContinuousMultilinearMap i.cycleRange.symm =
      ((-1 : ℝ) ^ (i : ℕ)) • α.toContinuousMultilinearMap := by
  ext v
  have h := α.toAlternatingMap.map_perm v i.cycleRange.symm
  change α (v ∘ i.cycleRange.symm) = ((-1 : ℝ) ^ (i : ℕ)) * α v
  change α (v ∘ i.cycleRange.symm) = Equiv.Perm.sign i.cycleRange.symm • α v at h
  rw [h, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
  simp only [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- Pairing the unnormalized alternating covariant sum with a genuine form
multiplies the raw tensor pairing by the output degree. -/
theorem inner0S_alternating_covariant_sum {k : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SSpace (k + 1) I x)
    (α : TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    inner0S g x (k + 1)
      (∑ i : Fin (k + 1), ((-1 : ℝ) ^ (i : ℕ)) • A.domDomCongr i.cycleRange.symm)
      α.toContinuousMultilinearMap =
      ((k + 1 : ℕ) : ℝ) * inner0S g x (k + 1) A α.toContinuousMultilinearMap := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  have hterm (i : Fin (k + 1)) :
      inner0S g x (k + 1) (((-1 : ℝ) ^ (i : ℕ)) • A.domDomCongr i.cycleRange.symm)
        α.toContinuousMultilinearMap = inner0S g x (k + 1) A α.toContinuousMultilinearMap := by
    have h := inner0S_domDomCongr g x b (metricInverseInBasis_of_orthonormal g b hb)
      i.cycleRange.symm A α.toContinuousMultilinearMap
    erw [alternatingTensor_cycleRange x α i, inner0S_smul_right] at h
    erw [inner0S_smul_left]
    exact h
  have hsum (t : Finset (Fin (k + 1))) :
      inner0S g x (k + 1)
          (∑ i ∈ t, ((-1 : ℝ) ^ (i : ℕ)) • A.domDomCongr i.cycleRange.symm)
          α.toContinuousMultilinearMap =
        ∑ i ∈ t, inner0S g x (k + 1)
          (((-1 : ℝ) ^ (i : ℕ)) • A.domDomCongr i.cycleRange.symm)
          α.toContinuousMultilinearMap := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h := inner0S_smul_left g x (k + 1) 0 (0 : Tensor0SSpace (k + 1) I x) α.toContinuousMultilinearMap
      simpa only [zero_smul, zero_mul] using h
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      erw [inner0S_add_left]
      rw [ih]
  rw [hsum]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end IndexTheory
