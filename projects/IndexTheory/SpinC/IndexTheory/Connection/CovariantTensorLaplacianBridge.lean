import DifferentialGeometry.Geometry.Connection.Laplacian.RankZero
import DifferentialGeometry.Geometry.Connection.Laplacian.CovariantTensor

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorRSNabla
open DifferentialGeometry.Tensor0SNabla DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The mixed-tensor connection Laplacian agrees with the traced canonical
second covariant derivative on every covariant tensor degree. -/
theorem rawTensorConnLap_toRS0_eq_roughLap0SField
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A : Tensor0SField (I := I) (M := M) (n := ∞) s) (x : M) :
    rawTensorConnLap g 0 s (fun y => A.toTensorRSField ∞ y) x =
      Tensor0SSpace.toRS0 (roughLap0SField g A x) := by
  rw [← rawBundleConnLap_multilinear_eq_roughLap0SField g A x]
  by_cases hdim : Module.finrank ℝ E = 0
  · unfold rawTensorConnLap rawBundleConnLap
    simp [hdim, Tensor0SSpace.toRS0]
    apply ContinuousLinearMap.ext
    intro D
    exact (smul_zero (tensor0SSpaceEvalScalar (I := I) x D)).symm
  · let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
    rw [rawLap_toRS0]
    congr 1
    change (∑ i : Fin (Module.finrank ℝ E),
      ((tensor0SCovariantDerivative I M s (LeviCivita g))
        (fun y => (tensor0SCovariantDerivative I M s (LeviCivita g))
          (fun z => A z) y (smoothOrthoFrame g x i y)) x
            (smoothOrthoFrame g x i x) -
        (tensor0SCovariantDerivative I M s (LeviCivita g)) (fun y => A y) x
          ((LeviCivita g) (smoothOrthoFrame g x i) x (smoothOrthoFrame g x i x)))) = _
    rw [tensor0SCovariantDerivative_eq_multilinear]
    rfl

end DifferentialGeometry.Geometry.Connection
