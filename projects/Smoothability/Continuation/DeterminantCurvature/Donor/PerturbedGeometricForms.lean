import Continuation.DeterminantCurvature.Donor.AddDeterminant
import Continuation.DeterminantCurvature.Donor.SmoothImaginaryOneForm
import Continuation.DeterminantCurvature.Donor.GeometricForms

/-! Exact donor determinant perturbation slice; see Difference/provenance.json. -/

namespace IndexTheory.Index.Spin4.VariationWeitzenbock4
noncomputable section
open Bundle Filter Set DifferentialGeometry
open scoped Manifold ContDiff Topology

section SmoothPerturbation
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [I.Boundaryless]

variable {ι : Type*} {C : SpinCCocycle4 I M ι}

variable [T2Space M] [SigmaCompactSpace M]
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hmatch : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
    (C.baseSet i))

/-- The same original spin-c connection, perturbed on its determinant line
by the imaginary multiple of a genuine smooth real cotangent section. -/
def perturbedGeometricForms (b : SmoothRealOneForm (I := I) (M := M)) : SpinCConnectionForms4 C :=
  (BundleDiracComposition4.geometricForms g q hmatch hq).addDeterminant
    (imaginaryOneForm b) (imaginaryOneForm_imaginary b)

omit [I.Boundaryless] in
/-- All frame regularity follows from the actual reference geometry and
smoothness of the real cotangent section; it is not a new input field. -/
theorem perturbedGeometricForms_regularity (b : SmoothRealOneForm (I := I) (M := M)) :
    SpinCFrameRegularity4 (perturbedGeometricForms g q hmatch hq b) g q := by
  apply (BundleDiracComposition4.geometricForms_regularity g q hmatch hq).addDeterminant
  intro i j x hx
  exact (contMDiffAt_imaginaryOneForm_apply b
    ((hq i (EuclideanSpace.single j 1)).contMDiffAt
      ((C.isOpen_baseSet i).mem_nhds hx))).contMDiffWithinAt

end SmoothPerturbation

end
end IndexTheory.Index.Spin4.VariationWeitzenbock4
