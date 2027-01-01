import Continuation.SignatureRicciTrace.All
import Continuation.SignatureOriginalCurvature.MetricComparison
import Continuation.SignatureMetricHodge.MetricComparison

/-! Original trace, Ricci, coordinate compatibility and nonzero normalization consumers. -/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators

section Algebra
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

private theorem trace_identity {Idx : Type*} [Fintype Idx] (b : Module.Basis Idx 𝕜 E) :
    modelContractTrace (𝕜 := 𝕜) (E := E) 0 0
      (ContinuousLinearMap.id 𝕜 (Tensor0SModel 1 𝕜 E))
      (ContinuousMultilinearMap.constOfIsEmpty 𝕜 (fun _ : Fin 0 => E) 1) Fin.elim0 =
        (Fintype.card Idx : 𝕜) := by
  classical
  rw [model_contract_trace_apply_basis b]
  calc
    _ = ∑ _ : Idx, (1 : 𝕜) := by
      apply Finset.sum_congr rfl
      intro i _
      change Bundle.continuousMultilinearMap.modelProduct 1 0
        ((continuousMultilinearCurryFin1 𝕜 E 𝕜).symm
          (LinearMap.toContinuousLinearMap (b.coord i)))
        (ContinuousMultilinearMap.constOfIsEmpty 𝕜 (fun _ : Fin 0 => E) 1)
        (Fin.cons (b i) Fin.elim0) = 1
      rw [Bundle.continuousMultilinearMap.modelProduct_apply]
      change b.coord i (b i) * 1 = 1
      simp [Module.Basis.coord_apply]
    _ = _ := by simp

example (r s : ℕ) (T : TensorRSModel (1 + r) (s + 1) 𝕜 E) (e : E ≃L[𝕜] E) :
    modelContractTrace (𝕜 := 𝕜) (E := E) r s
      ((modelCovariantChange (𝕜 := 𝕜) (E := E) (s + 1) e.toContinuousLinearMap).comp
        (T.comp (modelCovariantChange (𝕜 := 𝕜) (E := E) (1 + r) e.symm.toContinuousLinearMap))) =
      (modelCovariantChange (𝕜 := 𝕜) (E := E) s e.toContinuousLinearMap).comp
        ((modelContractTrace (𝕜 := 𝕜) (E := E) r s T).comp
          (modelCovariantChange (𝕜 := 𝕜) (E := E) r e.symm.toContinuousLinearMap)) := by
  apply model_contract_trace_naturality
  ext v
  exact e.apply_symm_apply v
example : modelContractTrace (𝕜 := ℝ) (E := ℝ) 0 0
    (ContinuousLinearMap.id ℝ (Tensor0SModel 1 ℝ ℝ))
    (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => ℝ) 1) Fin.elim0 = 1 := by
  simpa using trace_identity (Module.Basis.singleton Unit ℝ)

example : modelContractTrace (𝕜 := ℝ) (E := Fin 0 → ℝ) 0 0
    (ContinuousLinearMap.id ℝ (Tensor0SModel 1 ℝ (Fin 0 → ℝ)))
    (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => Fin 0 → ℝ) 1)
      Fin.elim0 = 0 := by
  simpa using trace_identity (Pi.basisFun ℝ (Fin 0))
end Algebra

section Bundles
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  (n : WithTop ℕ∞) [IsManifold I (n + 1) M]

example (r s : ℕ) (T : TensorRSField (I := I) (M := M) n (1 + r) (s + 1)) (x : M) :
    contractTensorRSField n r s T x = contractTrace (I := I) r s x (T x) :=
  contractTensorRSField_apply n r s T x

example (r s : ℕ) (T : TensorRSField (I := I) (M := M) n (1 + r) (s + 1)) :
    ContMDiff I (I.prod 𝓘(𝕜, TensorRSModel r s 𝕜 E)) n
      (fun x => TotalSpace.mk' (TensorRSModel r s 𝕜 E) x (contractTensorRSField n r s T x)) :=
  (contractTensorRSField n r s T).contMDiff

example (r s : ℕ) (x : M) (T : TensorRSSpace (1 + r) (s + 1) I x) :
    tensorRSSpaceContinuousLinearEquiv (I := I) r s x (contractTrace (I := I) r s x T) =
      modelContractTrace (𝕜 := 𝕜) (E := E) r s
        (tensorRSSpaceContinuousLinearEquiv (I := I) (1 + r) (s + 1) x T) := by
  rw [contract_trace_apply, ContinuousLinearEquiv.apply_symm_apply]
end Bundles

section Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

example (g : SmoothRiemannianMetric I M) (x : M) :
    metricRicciAt g x = ricciFromRm13At (metricRm13At g x) := metricRicciAt_eq_trace g x

example [T2Space M] (g : SmoothRiemannianMetric I M) (x : M) :
    metricRicci g x = metricRicciAt g x := metricRicci_apply g x

example [T2Space M] (g : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun x => TotalSpace.mk' (Tensor0SModel 2 ℝ E) x (metricRicci g x)) :=
  (metricRicci g).contMDiff

example [T2Space M] [BoundarylessManifold I M]
    {Idx : Type*} [Fintype Idx] (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis Idx ℝ (TangentSpace I x)) (Y Z : TangentSpace I x) :
    metricRicciAt g x (vec2 Y Z) =
      ∑ a, b.coord a (riemannOp (LeviCivita g) x (b a) Y Z) := by
  rw [metricRicciAt_eq_trace, ricciFromRm13At_apply_basis_trace b]
  apply Finset.sum_congr rfl
  intro a _
  rw [metricRm13At_apply_riemannOp, cotangentToDual_dualToCotangent]

example (g : SmoothRiemannianMetric I M) (x : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (inferInstance : NormedAddCommGroup (TangentSpace I x)) =
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology :=
  (tangentMetricData_normedAddCommGroup_eq g x).symm
end Real
