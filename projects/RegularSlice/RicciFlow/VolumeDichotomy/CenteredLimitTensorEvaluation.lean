/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredLimitVectorJets

/-! # Passing genuine two-tensor evaluations through fixed chart convergence -/
noncomputable section
open Bundle Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Exact finite coordinate expansion of any genuine covariant two-tensor. -/
theorem centeredTensorEvaluation_expand (p x : M)
    (B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (v w : E) :
    B (trivFromE (I := I) p x v) (trivFromE (I := I) p x w) =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        (chartModelBasis E).repr v i * (chartModelBasis E).repr w j *
          B (chartBasisVecFiber (I := I) p i x) (chartBasisVecFiber (I := I) p j x) := by
  classical
  let b := chartModelBasis E
  have hv : trivFromE (I := I) p x v = ∑ i, b.repr v i • chartBasisVecFiber p i x := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul]
    rfl
  have hw : trivFromE (I := I) p x w = ∑ i, b.repr w i • chartBasisVecFiber p i x := by
    conv_lhs => rw [← b.sum_repr w]
    simp only [map_sum, map_smul]
    rfl
  rw [hv, hw]
  have hL : B (∑ i, b.repr v i • chartBasisVecFiber (I := I) p i x) =
      ∑ i, b.repr v i • B (chartBasisVecFiber (I := I) p i x) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [hL, sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_apply, smul_eq_mul, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul]
  ring

/-- Actual coefficient and vector convergence suffice for actual tensor evaluation;
no complete patch or additional tensor convergence contract is required. -/
theorem centeredLimit_tensor_evaluation_tendsto
    {α : Type*} {l : Filter α} (p x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (B : α → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (BLim : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (v w : α → TangentSpace I x) (vLim wLim : TangentSpace I x)
    (hB : ∀ i j, Tendsto (fun n => B n (chartBasisVecFiber (I := I) p i x)
      (chartBasisVecFiber (I := I) p j x)) l
        (𝓝 (BLim (chartBasisVecFiber (I := I) p i x) (chartBasisVecFiber (I := I) p j x))))
    (hv : Tendsto (fun n => trivToE (I := I) p x (v n)) l
      (𝓝 (trivToE (I := I) p x vLim)))
    (hw : Tendsto (fun n => trivToE (I := I) p x (w n)) l
      (𝓝 (trivToE (I := I) p x wLim))) :
    Tendsto (fun n => B n (v n) (w n)) l (𝓝 (BLim vLim wLim)) := by
  have hex (A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      (a b : TangentSpace I x) : A a b = ∑ i, ∑ j,
        (chartModelBasis E).repr (trivToE (I := I) p x a) i *
        (chartModelBasis E).repr (trivToE (I := I) p x b) j *
        A (chartBasisVecFiber (I := I) p i x) (chartBasisVecFiber (I := I) p j x) := by
    simpa only [trivFromE_trivToE (I := I) p hx] using
      centeredTensorEvaluation_expand p x A (trivToE (I := I) p x a) (trivToE (I := I) p x b)
  have hf : (fun n => B n (v n) (w n)) = (fun n => ∑ i, ∑ j,
      (chartModelBasis E).repr (trivToE (I := I) p x (v n)) i *
      (chartModelBasis E).repr (trivToE (I := I) p x (w n)) j *
      B n (chartBasisVecFiber (I := I) p i x) (chartBasisVecFiber (I := I) p j x)) :=
    funext fun n => hex (B n) (v n) (w n)
  rw [hf, hex BLim vLim wLim]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact (((chartModelBasis E).coord i).toContinuousLinearMap.continuous.tendsto _ |>.comp hv).mul
    (((chartModelBasis E).coord j).toContinuousLinearMap.continuous.tendsto _ |>.comp hw)
      |>.mul (hB i j)

end RicciFlow.VolumeDichotomy
