import IndexTheory.Geometry.AngularTransgression
import IndexTheory.Integration.CylinderStokes

/-! # The exact integral transgression on a smooth cylinder -/
noncomputable section
open Bundle Manifold Set Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent

namespace IndexTheory.AngularForm
variable {P : Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
  {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (Euclidean4 × Euclidean4) - finrank ℝ ℝ) → ℝ)

/-- The upper angular integral plus the actual projected Euler integral equals
its lower angular integral. Both face maps come from the same smooth cylinder;
the transgression identity is derived from the Levi–Civita construction. -/
theorem integral_four_cylinder
    {a b : ℝ} (hab : a < b)
    (C : Topology.SmoothBoundaryAtlas ((𝓡 3).prod 𝓘(ℝ,ℝ)) 4
      (univ ×ˢ Icc a b : Set (P × ℝ)))
    (q : SmoothRiemannianMetric (𝓡 3) P) (oP : ManifoldOrientation (𝓡 3) P 3)
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace ↥(univ ×ˢ Icc a b : Set (P × ℝ)) :=
      isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
    ∀ (H : C^∞⟮𝓡∂ 4, ↥(univ ×ˢ Icc a b : Set (P × ℝ)); SModel, MetricUnitTangent g⟯),
    integralTopForm q oP
      (DifferentialForm.pullback (H ∘ C.cylinderSlice b ⟨hab.le,le_rfl⟩)
        (H.contMDiff.comp (C.cylinderSlice b ⟨hab.le,le_rfl⟩).contMDiff) (four g o)) +
    integralTopForm (C.inducedMetric (q.prod (euclideanMetric (E := ℝ))))
      (C.orientation (timeFirstOrientation q oP))
      (DifferentialForm.pullback (projection g ∘ H)
        ((projection g).contMDiff.comp H.contMDiff) (EulerForm.four g o)) =
    integralTopForm q oP
      (DifferentialForm.pullback (H ∘ C.cylinderSlice a ⟨le_rfl,hab.le⟩)
        (H.contMDiff.comp (C.cylinderSlice a ⟨le_rfl,hab.le⟩).contMDiff) (four g o)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace ↥(univ ×ˢ Icc a b : Set (P × ℝ)) :=
    isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
  dsimp only
  intro H
  have hs := C.integralTopForm_pullback_sub_eq_of_cylinder hab q oP (four g o) H
  rw [exteriorDerivative_four] at hs
  change _ = integralTopForm _ _ (DifferentialForm.pullback H H.contMDiff
    ((-1 : ℝ) • DifferentialForm.pullback (projection g) (projection g).contMDiff
      (EulerForm.four g o))) at hs
  rw [DifferentialForm.pullback_smul, integralTopForm_smul,
    ← DifferentialForm.pullback_comp] at hs
  linarith

end IndexTheory.AngularForm
