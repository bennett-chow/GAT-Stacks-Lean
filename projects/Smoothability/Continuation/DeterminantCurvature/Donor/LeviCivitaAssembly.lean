import Continuation.DeterminantCurvature.Donor.CartanSkew
import Continuation.DeterminantCurvature.Donor.CartanSmoothness
import Continuation.DeterminantCurvature.Donor.CartanOverlap
import Continuation.SpinCCompatibility.Donor.FrameRegularity4

/-! Selected donor assembly slice with receiving support proofs.
Exact original sources and adaptations are recorded in Evidence/donor-provenance.json. -/

namespace IndexTheory.Index.Spin4
noncomputable section
open Bundle Filter Set
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology


section Cocycle
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x : M, MetricTangentCoframe g x)

variable [T2Space M] [BoundarylessManifold I M]

/-- Genuine spin-c connection coefficients with the tangent component
produced by Levi–Civita. Only the unitary determinant connection data are
supplied separately; no global determinant square root is used. -/
def leviCivitaSpinCConnectionForms
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i))
    (α : ι → ∀ x : M, TangentSpace I x →L[ℝ] ℂ)
    (hαimag : ∀ i, ∀ x ∈ C.baseSet i, ∀ X : TangentSpace I x, star (α i x X) = -α i x X)
    (hαoverlap : ∀ i j, ∀ x ∈ C.baseSet i ∩ C.baseSet j, ∀ X : TangentSpace I x,
      α j x X = α i x X - (spinCDeterminant (C.transition i j x) : ℂ)⁻¹ *
        mvfderiv I (fun y => (spinCDeterminant (C.transition i j y) : ℂ)) x X) :
    SpinCConnectionForms4 C where
  tangentForm i := leviCivitaCartanForm g (q i)
  determinantForm := α
  tangent_skew i x hx X := leviCivitaCartanForm_skew g (q i)
    (fun u => ((hq i u).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx)).of_le (by simp)) X
  determinant_imaginary := hαimag
  tangent_overlap := leviCivitaCartanForm_overlap g q hmatch hq
  determinant_overlap := hαoverlap

omit [T2Space M] [BoundarylessManifold I M] in
/-- Local smoothness of the geometric frame and determinant components
produces the existing regularity contract for the actual LC spin-c connection. -/
theorem leviCivitaSpinCConnectionForms_regularity
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i))
    (α : ι → ∀ x : M, TangentSpace I x →L[ℝ] ℂ)
    (hαimag : ∀ i, ∀ x ∈ C.baseSet i, ∀ X : TangentSpace I x, star (α i x X) = -α i x X)
    (hαoverlap : ∀ i j, ∀ x ∈ C.baseSet i ∩ C.baseSet j, ∀ X : TangentSpace I x,
      α j x X = α i x X - (spinCDeterminant (C.transition i j x) : ℂ)⁻¹ *
        mvfderiv I (fun y => (spinCDeterminant (C.transition i j y) : ℂ)) x X)
    (hαsmooth : ∀ (i : ι) (a : Fin 4), ContMDiffOn I 𝓘(ℝ, ℂ) ∞
      (fun x => α i x (((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)))
      (C.baseSet i)) :
    SpinCFrameRegularity4
      (leviCivitaSpinCConnectionForms g q hmatch hq α hαimag hαoverlap) g q where
  frame_smooth i a := hq i (EuclideanSpace.single a 1)
  tangent_smooth i a _x hx :=
    (contMDiffAt_leviCivitaCartanForm_vector g (q i) (C.isOpen_baseSet i) (hq i) hx
      ((hq i (EuclideanSpace.single a 1)).contMDiffAt
        ((C.isOpen_baseSet i).mem_nhds hx))).contMDiffWithinAt
  determinant_smooth := hαsmooth

end Cocycle
end
end IndexTheory.Index.Spin4
