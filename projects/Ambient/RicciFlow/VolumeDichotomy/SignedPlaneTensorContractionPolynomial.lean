/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedPlaneTensorContraction
import DifferentialGeometry.Geometry.Connection.LeviCivita.Curvature.Sections

/-! # A global contraction polynomial for the actual signed plane tensor

The only variable tensor factors are the curvature and the lowered normal.
The formula remains valid when the smooth normal representative is not unit.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual Ricci tensor written with the ordinary inverse metric trace. -/
def signedRicciContraction (g : SmoothRiemannianMetric I M)
    (R : Tensor0SField (I := I) (M := M) ∞ 4) :
    Tensor0SField (I := I) (M := M) ∞ 2 :=
  metricTraceFirstTwoField g (Tensor0SField.domDomCongr ∞ covariantFourTracePerm R)

theorem signedRicciContraction_actual (g : SmoothRiemannianMetric I M) :
    signedRicciContraction g (metricRm04 g) = metricRicci g := by
  have h := levi_civita_ricci_section_eq_riemann_trace g
  have hRic : metricRicci g = metricTraceCovariantFourField g (metricRm04 g) := by
    simpa only [metricRicci,metricRm04,metricCov] using h
  rw [hRic]
  ext x v
  rfl

/-- Rank-zero scalar curvature contraction. -/
def signedScalarContraction (g : SmoothRiemannianMetric I M)
    (R : Tensor0SField (I := I) (M := M) ∞ 4) :
    Tensor0SField (I := I) (M := M) ∞ 0 :=
  metricTraceFirstTwoField g (signedRicciContraction g R)

theorem signedScalarContraction_actual (g : SmoothRiemannianMetric I M)
    (x : M) (v : Fin 0 → TangentSpace I x) :
    signedScalarContraction g (metricRm04 g) x v = metricScalarAt g x := by
  rw [signedScalarContraction,signedRicciContraction_actual,metricTraceFirstTwoField_apply,
    metricTraceFirstTwo0STensor_apply,metricTraceFirstTwo0SAt,metricScalarAt_def,
    ← metricRicci_apply]
  congr 1
  ext slots
  have hv : slots = vec2 (slots 0) (slots 1) := by
    funext i
    fin_cases i <;> rfl
  rw [hv,freezeFirstTwo0S_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Evaluate a two-tensor twice against the metric-raised covector. -/
def signedDoubleInsertion (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) ∞ 2)
    (β : Tensor0SField (I := I) (M := M) ∞ 1) :
    Tensor0SField (I := I) (M := M) ∞ 0 :=
  signedCovectorInsertion g (signedCovectorInsertion g A β) β

/-- Pull back a two-tensor by Id − ν⊗ν using the covector β=ν-flat.
This is a contraction polynomial even for nonunit ν. -/
def signedNormalComplementContraction (g : SmoothRiemannianMetric I M)
    (β : Tensor0SField (I := I) (M := M) ∞ 1)
    (A : Tensor0SField (I := I) (M := M) ∞ 2) :
    Tensor0SField (I := I) (M := M) ∞ 2 :=
  A - tensor0SFieldProduct ∞ β (signedCovectorInsertion g A β) -
    tensor0SFieldProduct ∞
      (signedCovectorInsertion g (Tensor0SField.domDomCongr ∞ (Equiv.swap 0 1) A) β) β +
    tensor0SFieldProduct (s := 0) (q := 2) ∞ (signedDoubleInsertion g A β)
      (tensor0SFieldProduct ∞ β β)

/-- The curvature expression before the polynomial normal complement. -/
def signedHorizontalContraction (g : SmoothRiemannianMetric I M)
    (R : Tensor0SField (I := I) (M := M) ∞ 4)
    (β : Tensor0SField (I := I) (M := M) ∞ 1) :
    Tensor0SField (I := I) (M := M) ∞ 2 :=
  tensor0SFieldProduct (s := 0) (q := 2) ∞
    ((1/2 : ℝ) • signedScalarContraction g R -
      signedDoubleInsertion g (signedRicciContraction g R) β) (metricTensorField g) -
    signedRicciContraction g R +
    signedCovectorInsertion g
      (signedCovectorInsertion g (Tensor0SField.domDomCongr ∞ covariantFourTracePerm R) β) β

/-- An all-covariant contraction polynomial in Rm, ν-flat and the parallel metric. -/
def signedPlaneContractionPolynomial (g : SmoothRiemannianMetric I M)
    (R : Tensor0SField (I := I) (M := M) ∞ 4)
    (β : Tensor0SField (I := I) (M := M) ∞ 1) :
    Tensor0SField (I := I) (M := M) ∞ 2 :=
  signedNormalComplementContraction g β (signedHorizontalContraction g R β)

omit [T2Space M] in
private theorem zero_product_apply
    (A : Tensor0SField (I := I) (M := M) ∞ 0)
    (B : Tensor0SField (I := I) (M := M) ∞ 2)
    (x : M) (v : Fin 2 → TangentSpace I x) :
    tensor0SFieldProduct ∞ A B x v = A x Fin.elim0 * B x v := by
  rw [tensor0SField_product_apply]
  congr 1
  · congr 1
    exact Subsingleton.elim _ _
  · congr 1
    funext i
    exact congrArg v (Fin.ext (Nat.zero_add _))

omit [T2Space M] in
private theorem doubleInsertion_lowered (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) ∞ 2)
    (ν : SmoothTangentField (I := I) (M := M)) (x : M)
    (v : Fin 0 → TangentSpace I x) :
    signedDoubleInsertion g A (smoothTensorInsertFirst (metricTensorField g) ν) x v =
      A x ![ν x,ν x] := by
  rw [signedDoubleInsertion,signedCovectorInsertion_lowered,
    signedCovectorInsertion_lowered,smoothTensorInsertFirst_apply,
    smoothTensorInsertFirst_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [T2Space M] in
theorem signedNormalComplementContraction_actual (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) ∞ 2)
    (ν : SmoothTangentField (I := I) (M := M)) :
    signedNormalComplementContraction g (smoothTensorInsertFirst (metricTensorField g) ν) A =
      normalComplementTwoTensor g ν A := by
  unfold signedNormalComplementContraction normalComplementTwoTensor
  rw [signedCovectorInsertion_lowered,signedCovectorInsertion_lowered]
  ext x v
  simp only [ContMDiffSection.coe_add,ContMDiffSection.coe_sub,Pi.add_apply,Pi.sub_apply,
    Tensor0SSpace.add_apply,Tensor0SSpace.sub_apply,zero_product_apply,
    doubleInsertion_lowered,tensor0SField_smulByFun_apply,Tensor0SSpace.smul_apply,
    smul_eq_mul]

theorem signedHorizontalContraction_actual (g : SmoothRiemannianMetric I M)
    (ν : SmoothTangentField (I := I) (M := M)) :
    signedHorizontalContraction g (metricRm04 g)
        (smoothTensorInsertFirst (metricTensorField g) ν) =
      horizontalEinsteinCurvatureTensor g ν := by
  unfold signedHorizontalContraction horizontalEinsteinCurvatureTensor
  rw [signedRicciContraction_actual,signedCovectorInsertion_lowered,
    signedCovectorInsertion_lowered]
  ext x v
  simp only [ContMDiffSection.coe_add,ContMDiffSection.coe_sub,Pi.add_apply,Pi.sub_apply,
    Tensor0SSpace.add_apply,Tensor0SSpace.sub_apply,zero_product_apply,
    ContMDiffSection.coe_smul,Pi.smul_apply,Tensor0SSpace.smul_apply,
    signedScalarContraction_actual,doubleInsertion_lowered,
    tensor0SField_smulByFun_apply,smul_eq_mul]
  have hn : smoothTensorInsertFirst
      (smoothTensorInsertFirst
        (Tensor0SField.domDomCongr ∞ covariantFourTracePerm (metricRm04 g)) ν) ν =
      normalCurvatureTensor g ν := by
    ext y slots
    have hs : slots = ![slots 0,slots 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hs,normalCurvatureTensor_apply]
    simp only [smoothTensorInsertFirst_apply,Tensor0SField.domDomCongr_apply,
      Tensor0SSpace.domDomCongr_apply]
    congr 1
    funext i
    fin_cases i <;> simp [covariantFourTracePerm]
  rw [hn]
  ring

/-- Global equality with the genuine signed plane curvature field. In particular
the equality may be differentiated twice without any unit-normal extension premise. -/
theorem signedPlaneContractionPolynomial_actual (g : SmoothRiemannianMetric I M)
    (ν : SmoothTangentField (I := I) (M := M)) :
    signedPlaneContractionPolynomial g (metricRm04 g)
        (smoothTensorInsertFirst (metricTensorField g) ν) = signedPlaneTensor g ν := by
  rw [signedPlaneContractionPolynomial,signedHorizontalContraction_actual,
    signedNormalComplementContraction_actual,signedPlaneTensor]

end RicciFlow.VolumeDichotomy
