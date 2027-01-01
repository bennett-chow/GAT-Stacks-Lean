import IndexTheory.Index.RadiusBoundaryChartData
import IndexTheory.Index.RetainedNativeBoundary
import IndexTheory.Index.FixedBoundaryModel

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.RadiusBoundaryPoint
open Set Topology
open scoped ContDiff Manifold
open EquivariantRadialRegularity SplitSubmersionLevelSet
variable {A E F K : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  {f : A × E → F} {ℓ : E →L[ℂ] ℂ} {P : (A × E) →L[ℝ] K} {c : ℝ}
  {S : Set (A × E)} {D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}

/-- Exact actual quotient coordinates at EVERY retained positive-phase point
of the chart, retaining its original representative and signed radius. -/
theorem quotient_coordinates (C : RadiusBoundaryChartData.Data f ℓ P c S D)
    (act : MulAction Circle S)
    (q : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
      (FixedBoundaryModel.Halfspace D.ker))
    (hC : C.Spec act q) (x : S) (hx : x.val ∈ C.chart.source)
    (hphase : x.val.2 ∈ CirclePhaseSlice.sliceSet ℓ) :
    (q (@Quotient.mk S (@MulAction.orbitRel Circle S _ act) x)).val=
      (kernelProjection D C.rightInverse C.comp_rightInverse x.val,radiusSq P x.val-c) := by
  let v := RetainedHalfspaceQuotient.pointParameter C.chart f ℓ P c C.chart_eq S
    C.source_positive C.local_member x hx hphase
  have hv : C.representative v=x :=
    RetainedHalfspaceQuotient.parameterSlice_pointParameter C.chart f ℓ P c C.chart_eq S
      C.source_positive C.local_member x hx hphase
  have h := hC.2.2.1 v
  rw [hv] at h
  exact congrArg Subtype.val h

/-- The actual native boundary condition is exactly radiusSq P x=c, for the
same representative, projection and radius used to build the chart. -/
theorem native_boundary_iff_radius
    (C : RadiusBoundaryChartData.Data f ℓ P c S D) (act : MulAction Circle S)
    (q : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
      (FixedBoundaryModel.Halfspace D.ker)) (hC : C.Spec act q)
    (x : S) (hx : x.val ∈ C.chart.source) (hphase : x.val.2 ∈ CirclePhaseSlice.sliceSet ℓ)
    (n : ℕ) (u : D.ker ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    [ChartedSpace (FixedBoundaryModel.Halfspace (EuclideanSpace ℝ (Fin n)))
      (UniversalCircleQuotient4.orbitQuotient act)]
    [IsManifold (RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin n))) ∞
      (UniversalCircleQuotient4.orbitQuotient act)]
    (hatlas : FixedBoundaryModel.transportChart u q ∈
      atlas (FixedBoundaryModel.Halfspace (EuclideanSpace ℝ (Fin n)))
        (UniversalCircleQuotient4.orbitQuotient act)) :
    (RetainedHalfspaceModel.model (EuclideanSpace ℝ (Fin n))).IsBoundaryPoint
      (@Quotient.mk S (@MulAction.orbitRel Circle S _ act) x) ↔ radiusSq P x.val=c := by
  have hsource : @Quotient.mk S (@MulAction.orbitRel Circle S _ act) x ∈ q.source := by
    rw [hC.1]
    exact ⟨x,⟨hx,hphase⟩,rfl⟩
  rw [RetainedNativeBoundary.boundary_iff_zero (FixedBoundaryModel.transportChart u q) hatlas hsource]
  change (q (@Quotient.mk S (@MulAction.orbitRel Circle S _ act) x)).val.2=0 ↔ _
  rw [quotient_coordinates C act q hC x hx hphase]
  exact sub_eq_zero

end IndexTheory.Index.RadiusBoundaryPoint
#lint- only unusedArguments simpNF synTaut
