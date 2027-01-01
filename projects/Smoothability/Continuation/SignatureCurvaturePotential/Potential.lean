import Continuation.SignatureCurvaturePotential.OperatorField
import Continuation.SignatureScalarCurvature.MetricRicciComparison
import Continuation.SignatureTensorFields.KulkarniNomizu

/-! # The smooth curvature potential on actual two-forms

The tensor `-2 Rm - Ric KN g` induces the standard Ricci-slot-minus-twice-curvature
endomorphism. Its identification with the zero-order part of the Hodge
Laplacian is a separate differential identity, not an assumption here.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance twoFormModelFiniteDimensional :
    FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private local instance twoFormFiberFiniteDimensional (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

private theorem metricRm04_mem_algebraicCurvatureTensorSubmodule
    (g : SmoothRiemannianMetric I M) (x : M) :
    metricRm04At g x ∈ algebraicCurvatureTensorSubmodule (I := I) x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have h (X Y Z W : TangentSpace I x) :
      metricRm04At g x (vec4 X Y Z W) =
        (_root_.CovariantDerivative.leviCivitaConnection I M).riemannCurvatureTensor
          x X Y Z W := by
    rw [metricRm04At, CovariantDerivative.riemannCurvature04At_apply_curvatureTensor]
    change g.inner x W ((DifferentialGeometry.Geometry.Connection.LeviCivita g).curvatureTensor
      x X Y Z) = _
    rw [DifferentialGeometry.Geometry.Connection.LeviCivita_curvatureTensor_eq]
    exact g.symm x _ _
  apply mem_algebraicCurvatureTensorSubmodule_iff_symmetries.mpr
  refine ⟨?_, ?_, ?_⟩
  · intro X Y Z W
    simp only [tensor04StandardAt, h]
    exact _root_.CovariantDerivative.riemannCurvatureTensor_antisymm_first
      (_root_.CovariantDerivative.leviCivitaConnection I M) x X Y Z W
  · intro X Y Z W
    simp only [tensor04StandardAt, h]
    exact _root_.CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_antisymm_last
      (_root_.CovariantDerivative.leviCivitaConnection I M)
      (_root_.CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x X Y Z W
  · intro X Y Z W
    simp only [tensor04StandardAt, h]
    exact _root_.CovariantDerivative.riemannCurvatureTensor_cyclic_eq_zero
      (_root_.CovariantDerivative.leviCivitaConnection I M)
      (_root_.CovariantDerivative.torsion_leviCivitaConnection_eq_zero I) x X Y Z W

/-- Curvature tensor whose induced two-form operator is the Hodge curvature
potential. This construction works in every finite dimension. -/
def metricTwoFormCurvaturePotentialTensor (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) (n := ∞) 4 :=
  (-2 : ℝ) • metricRm04 g - kulkarniNomizuField (metricRicci g) (metricTensorField g)

/-- The curvature-potential tensor retains the full algebraic curvature symmetries. -/
theorem metricTwoFormCurvaturePotentialTensor_mem
    (g : SmoothRiemannianMetric I M) (x : M) :
    metricTwoFormCurvaturePotentialTensor g x ∈
      algebraicCurvatureTensorSubmodule (I := I) x := by
  have hv (u v : TangentSpace I x) : vec2 u v = ![u, v] := by
    funext a
    fin_cases a <;> rfl
  have hRic : ∀ u v : TangentSpace I x,
      metricRicci g x ![u, v] = metricRicci g x ![v, u] := by
    intro u v
    simpa only [metricRicci_apply, hv] using metricRicciAt_symm g x u v
  have hg : ∀ u v : TangentSpace I x,
      metricTensorField g x ![u, v] = metricTensorField g x ![v, u] := by
    intro u v
    exact g.symm x u v
  let S := algebraicCurvatureTensorSubmodule (I := I) x
  change (-2 : ℝ) • metricRm04 g x -
    kulkarniNomizuField (metricRicci g) (metricTensorField g) x ∈ S
  exact S.sub_mem (S.smul_mem _ (metricRm04_mem_algebraicCurvatureTensorSubmodule g x))
    (kulkarniNomizuField_mem_algebraicCurvatureTensorSubmodule _ _ x hRic hg)

/-- The actual smooth symmetric two-form curvature potential, bundled as a
smooth section of the endomorphism bundle. No orientation or global frame is needed. -/
def metricTwoFormCurvaturePotential (g : SmoothRiemannianMetric I M) :
    ContMDiffSection I ((E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ) ∞
      (fun x : M => (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
        TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  ⟨curvatureOperatorEndomorphismField g (metricTwoFormCurvaturePotentialTensor g)
      (metricTwoFormCurvaturePotentialTensor_mem g),
    curvatureOperatorEndomorphismField_contMDiff g (metricTwoFormCurvaturePotentialTensor g)
      (metricTwoFormCurvaturePotentialTensor_mem g)⟩

/-- The constructed potential is symmetric in the actual two-form metric. -/
theorem metricTwoFormCurvaturePotential_isSymmetric
    (g : SmoothRiemannianMetric I M) (x : M) :
    (twoFormMetricData g x).IsSymmetric
      (metricTwoFormCurvaturePotential g x).toLinearMap :=
  curvatureOperatorEndomorphismAt_isSymmetric g x _

end IndexTheory
