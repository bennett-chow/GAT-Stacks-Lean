/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Coordinates.ChartFrameBounds
import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.InverseGram
import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram
import RicciFlow.Analysis.MultilinearComponentNorms

/-!
# Uniform intrinsic tensor norm and chart component comparison

On a compact part of a fixed chart, the intrinsic Hilbert--Schmidt tensor norm and
the Euclidean norm of its coordinate components bound one another. Constants are
chosen before both the point and the tensor, including for tensors of rank zero.
-/

noncomputable section

open Set Bundle
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A uniform bound for the coordinate component norm by the intrinsic tensor norm.
The constant is independent of the point in the compact set and of the tensor. -/
private theorem exists_compL2_le_tensor0SFiberNorm_on_compact
    (g : SmoothRiemannianMetric I M) (p : M) (r : ℕ)
    {K : Set M} (hK : IsCompact K)
    (hchart : K ⊆ (trivializationAt E (TangentSpace I) p).baseSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ T : Tensor0SSpace r I x,
      compL2 (fun slots : Fin r → Fin (Module.finrank ℝ E) =>
        T (fun j => chartBasisVecFiber (I := I) p (slots j) x)) ≤
          C * tensor0SFiberNorm g x r T := by
  classical
  obtain ⟨R, hR, hframe⟩ := exists_pos_bound_chartBasisVec_on_compact g p hK hchart
  let D : ℝ := Real.sqrt (Fintype.card (Fin r → Fin (Module.finrank ℝ E))) * R ^ r
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D + 1, by positivity, fun x hx T => ?_⟩
  have hcomponent (slots : Fin r → Fin (Module.finrank ℝ E)) :
      |T (fun j => chartBasisVecFiber (I := I) p (slots j) x)| ≤
        tensor0SFiberNorm g x r T * R ^ r := by
    refine (abs_apply_le_norm0S g x r T _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    calc
      _ ≤ ∏ _j : Fin r, R := Finset.prod_le_prod₀
        (fun _ _ => Real.sqrt_nonneg _) (fun j _ => hframe x hx (slots j))
      _ = R ^ r := by simp
  have hs : compL2Sq (fun slots : Fin r → Fin (Module.finrank ℝ E) =>
      T (fun j => chartBasisVecFiber (I := I) p (slots j) x)) ≤
      (Fintype.card (Fin r → Fin (Module.finrank ℝ E)) : ℝ) *
        (tensor0SFiberNorm g x r T * R ^ r) ^ 2 := by
    unfold compL2Sq
    calc
      _ ≤ ∑ _slots : Fin r → Fin (Module.finrank ℝ E),
          (tensor0SFiberNorm g x r T * R ^ r) ^ 2 := by
        apply Finset.sum_le_sum
        intro slots _
        exact (sq_abs _).symm.trans_le
          (pow_le_pow_left₀ (abs_nonneg _) (hcomponent slots) 2)
      _ = _ := by simp
  have hnorm : compL2 (fun slots : Fin r → Fin (Module.finrank ℝ E) =>
      T (fun j => chartBasisVecFiber (I := I) p (slots j) x)) ≤
      D * tensor0SFiberNorm g x r T := by
    apply (Real.sqrt_le_sqrt hs).trans_eq
    have hT : 0 ≤ tensor0SFiberNorm g x r T := Real.sqrt_nonneg _
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq
      (mul_nonneg hT (pow_nonneg hR.le _))]
    dsimp [D]
    ring
  exact hnorm.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

/-- The intrinsic tensor norm is uniformly bounded by the coordinate component norm.
No smoothness of the tensor is required; only the fixed metric and compact chart enter. -/
private theorem exists_tensor0SFiberNorm_le_compL2_on_compact
    (g : SmoothRiemannianMetric I M) (p : M) (r : ℕ)
    {K : Set M} (hK : IsCompact K)
    (hchart : K ⊆ (trivializationAt E (TangentSpace I) p).baseSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ T : Tensor0SSpace r I x,
      tensor0SFiberNorm g x r T ≤ C *
        compL2 (fun slots : Fin r → Fin (Module.finrank ℝ E) =>
          T (fun j => chartBasisVecFiber (I := I) p (slots j) x)) := by
  classical
  obtain ⟨B, hB, hbound⟩ :=
    exists_abs_chartInvGramMatrix_le_of_lower_bound g p hK hchart 1 zero_lt_one
  let D : ℝ := Real.sqrt (((1 + (B + 1)) * (Module.finrank ℝ E : ℝ)) ^ r)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  refine ⟨D + 1, by positivity, fun x hx T => ?_⟩
  have hnear (i j : Fin (Module.finrank ℝ E)) :
      |chartInvGramMatrix g p x i j - (if i = j then (1 : ℝ) else 0)| ≤ B + 1 := by
    calc
      _ ≤ |chartInvGramMatrix g p x i j| + |(if i = j then (1 : ℝ) else 0)| :=
        abs_sub _ _
      _ ≤ B + 1 := add_le_add (hbound x hx g (fun _ => by simp) i j)
        (by split_ifs <;> simp)
  have hs := normSq0S_le_pow_sum_comp_sq g x r (chartBasisFamily p (hchart hx))
    (fun i j => chartInvGramMatrix g p x i j) (B + 1) (by positivity)
    (chartInvGram_inverse g p (hchart hx)) hnear T
  simp only [tensor0SComponent_apply, chartBasisFamily_apply, Fintype.card_fin] at hs
  have hnorm : tensor0SFiberNorm g x r T ≤ D *
      compL2 (fun slots : Fin r → Fin (Module.finrank ℝ E) =>
        T (fun j => chartBasisVecFiber (I := I) p (slots j) x)) := by
    exact (Real.sqrt_le_sqrt hs).trans_eq (Real.sqrt_mul (by positivity) _)
  exact hnorm.trans (mul_le_mul_of_nonneg_right (by linarith) (compL2_nonneg _))

/-- On a compact subset of a fixed chart, one positive constant compares the intrinsic
Hilbert--Schmidt norm and the Euclidean chart-component norm of every tensor at every point. -/
theorem exists_tensor0SFiberNorm_compL2_equivalence_on_compact
    (g : SmoothRiemannianMetric I M) (p : M) (r : ℕ)
    {K : Set M} (hK : IsCompact K)
    (hchart : K ⊆ (trivializationAt E (TangentSpace I) p).baseSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ T : Tensor0SSpace r I x,
      (tensor0SFiberNorm g x r T ≤ C *
        compL2 (fun slots : Fin r → Fin (Module.finrank ℝ E) =>
          T (fun j => chartBasisVecFiber (I := I) p (slots j) x))) ∧
      (compL2 (fun slots : Fin r → Fin (Module.finrank ℝ E) =>
          T (fun j => chartBasisVecFiber (I := I) p (slots j) x)) ≤
        C * tensor0SFiberNorm g x r T) := by
  obtain ⟨A, hA, ha⟩ := exists_tensor0SFiberNorm_le_compL2_on_compact g p r hK hchart
  obtain ⟨B, hB, hb⟩ := exists_compL2_le_tensor0SFiberNorm_on_compact g p r hK hchart
  refine ⟨max A B, hA.trans_le (le_max_left _ _), fun x hx T => ⟨?_, ?_⟩⟩
  · exact (ha x hx T).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (compL2_nonneg _))
  · exact (hb x hx T).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

/-- The same uniform norm comparison over a compact subset of the extended chart target.
The tensor is evaluated at the actual chart-inverse point. -/
theorem exists_tensor0SFiberNorm_compL2_equivalence_on_chart_compact
    (g : SmoothRiemannianMetric I M) (p : M) (r : ℕ)
    {K : Set E} (hK : IsCompact K) (hchart : K ⊆ (extChartAt I p).target) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ K,
      ∀ T : Tensor0SSpace r I ((extChartAt I p).symm y),
      (tensor0SFiberNorm g ((extChartAt I p).symm y) r T ≤ C *
        compL2 (fun slots : Fin r → Fin (Module.finrank ℝ E) =>
          T (fun j => chartBasisVecFiber (I := I) p (slots j)
            ((extChartAt I p).symm y)))) ∧
      (compL2 (fun slots : Fin r → Fin (Module.finrank ℝ E) =>
          T (fun j => chartBasisVecFiber (I := I) p (slots j)
            ((extChartAt I p).symm y))) ≤
        C * tensor0SFiberNorm g ((extChartAt I p).symm y) r T) := by
  have hc : IsCompact ((extChartAt I p).symm '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hchart)
  have hs : (extChartAt I p).symm '' K ⊆
      (trivializationAt E (TangentSpace I) p).baseSet := by
    rintro x ⟨y, hy, rfl⟩
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I p]
    exact (extChartAt I p).map_target (hchart hy)
  obtain ⟨C, hC, h⟩ := exists_tensor0SFiberNorm_compL2_equivalence_on_compact g p r hc hs
  exact ⟨C, hC, fun y hy T => h _ ⟨y, hy, rfl⟩ T⟩

end DifferentialGeometry.Tensor.Coordinates
