import Continuation.DeterminantCurvature.Donor.LeviCivitaAssembly
import Continuation.DeterminantCurvature.Reference.ReferenceConnection
import Continuation.SpinCCompatibility.Donor.DeterminantConnection4

/-! Selected donor assembly slice with receiving support proofs.
Exact original sources and adaptations are recorded in Evidence/donor-provenance.json. -/

namespace IndexTheory.Index.Spin4.BundleDiracComposition4
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : DifferentialGeometry.SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)


section ConstructedConnection
variable [T2Space M] [SigmaCompactSpace M]

/-- The actual Levi-Civita tangent forms and the constructed unitary
connection on the same determinant line; no connection forms are supplied. -/
def geometricForms
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i)) : SpinCConnectionForms4 C :=
  leviCivitaSpinCConnectionForms g q hmatch hq
    (DeterminantConnection4.determinantForm C)
    (fun i _x hx X => DeterminantConnection4.determinantForm_imaginary C i hx X)
    (fun i j _x hx X => DeterminantConnection4.determinantForm_overlap C i j hx X)

/-- The complete coefficient regularity contract follows from the actual
frame, Levi-Civita, and determinant producers. -/
theorem geometricForms_regularity
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i)) : SpinCFrameRegularity4 (geometricForms g q hmatch hq) g q :=
  leviCivitaSpinCConnectionForms_regularity g q hmatch hq
    (DeterminantConnection4.determinantForm C)
    (fun i _x hx X => DeterminantConnection4.determinantForm_imaginary C i hx X)
    (fun i j _x hx X => DeterminantConnection4.determinantForm_overlap C i j hx X)
    (fun i a => DeterminantConnection4.contMDiffOn_determinantForm_apply C i
      (hq i (EuclideanSpace.single a 1)))

/-- The line connection used by the geometric spin-c data is literally the
constructed smooth unitary connection on the original determinant bundle. -/
theorem geometricForms_determinantConnection_eq
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i)) :
    (geometricForms g q hmatch hq).determinantCovariantDerivative =
      DeterminantConnection4.determinantConnection C := rfl

end ConstructedConnection
end
end IndexTheory.Index.Spin4.BundleDiracComposition4
