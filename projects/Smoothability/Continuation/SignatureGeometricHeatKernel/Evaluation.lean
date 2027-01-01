import Continuation.SignaturePositiveHeatSmoothing.Global
import Continuation.SignatureBoundedSmoothObservation.Evaluation
import Continuation.SignatureSmoothTensorRepresentation.Frame

/-! Genuine bounded point evaluation of the smooth image of the original two-form heat. -/
noncomputable section
open Bundle Set TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff
namespace IndexTheory.Analysis
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

/-- Positive-time native heat as a linear map into the original smooth two-forms. -/
def smoothTwoFormHeatSemigroup (t : ℝ) (ht : 0 < t) :
    (tensorL2AlternatingProjection g 2).range →ₗ[ℝ] DifferentialForm I M 2 := by
  let F := fun v => (exists_smoothForm_twoFormHeatSemigroup g o ht v).choose
  let j := smoothFormToAlternatingL2 g 2
  let S := twoFormHeatSemigroup g o t
  have hF (v) : j (F v) = S v := (exists_smoothForm_twoFormHeatSemigroup g o ht v).choose_spec
  refine { toFun := F, map_add' := ?_, map_smul' := ?_ }
  · intro v w
    apply smoothFormToAlternatingL2_injective g 2
    change j (F (v + w)) = j (F v + F w)
    exact (hF (v + w)).trans ((S.map_add v w).trans
      (((congrArg₂ (· + ·) (hF v) (hF w)).symm).trans (j.map_add _ _).symm))
  · intro c v
    apply smoothFormToAlternatingL2_injective g 2
    change j (F (c • v)) = j (c • F v)
    exact (hF (c • v)).trans ((S.map_smul c v).trans
      (((congrArg (c • ·) (hF v)).symm).trans (j.map_smul c _).symm))

theorem smoothFormToAlternatingL2_smoothTwoFormHeatSemigroup (t : ℝ) (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) :
    smoothFormToAlternatingL2 g 2 (smoothTwoFormHeatSemigroup g o t ht f) =
      twoFormHeatSemigroup g o t f :=
  (exists_smoothForm_twoFormHeatSemigroup g o ht f).choose_spec

private theorem exists_twoFormHeatEvaluation (t : ℝ) (ht : 0 < t) (x : M) :
    ∃ T : (tensorL2AlternatingProjection g 2).range →L[ℝ]
        (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
      ∀ f, T f = (smoothTwoFormHeatSemigroup g o t ht f) x := by
  classical
  obtain ⟨W, hx, B, hframe, _⟩ := exists_local_metric_tensor_frame g 2 x
  choose Z hZ using fun i => exists_bounded_smooth_observation g
    (twoFormHeatSemigroup g o t) (exists_smoothForm_twoFormHeatSemigroup g o ht) (B i)
  let D := fun i => (ContinuousMap.evalCLM ℝ x).comp (Z i)
  let T := ∑ i, (D i).smulRight (B i x)
  let P₀ : Tensor0SSpace 2 I x →ₗ[ℝ] (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
    { toFun := fun A => ContinuousMultilinearMap.normalizedAlternatizationCLM A
      map_add' := fun A B => map_add _ A B
      map_smul' := fun c A => map_smul _ c A }
  let P := P₀.toContinuousLinearMap
  refine ⟨P.comp T, fun f => ?_⟩
  let α := smoothTwoFormHeatSemigroup g o t ht f
  have he := smoothFormToAlternatingL2_smoothTwoFormHeatSemigroup g o t ht f
  have hf : T f = (α x).toContinuousMultilinearMap := by
    change (∑ i, (D i).smulRight (B i x)) f = _
    refine Eq.trans ?_ (hframe x hx (α x).toContinuousMultilinearMap)
    rw [_root_.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun c : ℝ => c • B i x) (hZ i f α he x)
  rw [ContinuousLinearMap.comp_apply, hf]
  exact ContinuousMultilinearMap.normalizedAlternatizationCLM_apply_toContinuousMultilinearMap _

/-- Bounded evaluation at an actual fiber of the native two-form heat. -/
def twoFormHeatEvaluation (t : ℝ) (ht : 0 < t) (x : M) :
    (tensorL2AlternatingProjection g 2).range →L[ℝ] (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (exists_twoFormHeatEvaluation g o t ht x).choose

theorem twoFormHeatEvaluation_apply (t : ℝ) (ht : 0 < t) (x : M)
    (f : (tensorL2AlternatingProjection g 2).range) :
    twoFormHeatEvaluation g o t ht x f = (smoothTwoFormHeatSemigroup g o t ht f) x :=
  (exists_twoFormHeatEvaluation g o t ht x).choose_spec f

end IndexTheory.Analysis
