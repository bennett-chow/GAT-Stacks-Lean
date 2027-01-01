import IndexTheory.Integration.CylinderStokes
import IndexTheory.Topology.SmoothDomainOpenInclusion
import IndexTheory.Topology.CylinderDomainAtlas

/-! # Stokes for a homotopy defined on an open cylinder neighborhood -/
noncomputable section
open Set Manifold Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry

namespace IndexTheory
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [BoundarylessManifold J N]

/-- A smooth homotopy on an open neighborhood of the closed cylinder satisfies
Stokes with the actual upper and lower maps and the time-first orientation.
The three-form need not be closed. -/
theorem integralTopForm_pullback_sub_eq_of_open_cylinder
    {a b : ℝ} (hab : a < b)
    (g : SmoothRiemannianMetric (𝓡 3) M) (o : ManifoldOrientation (𝓡 3) M 3)
    (η : DifferentialForm J N 3) (f₀ f₁ : C^∞⟮𝓡 3, M; J, N⟯)
    (U : TopologicalSpace.Opens (M × ℝ)) (hU : (univ ×ˢ Icc a b : Set (M × ℝ)) ⊆ (U : Set (M × ℝ)))
    (h : C^∞⟮(𝓡 3).prod 𝓘(ℝ,ℝ), U; J, N⟯)
    (h₀ : ∀ x, h ⟨(x,a), hU ⟨mem_univ _,le_rfl,hab.le⟩⟩ = f₀ x)
    (h₁ : ∀ x, h ⟨(x,b), hU ⟨mem_univ _,hab.le,le_rfl⟩⟩ = f₁ x) :
    let C := Topology.cylinderBoundaryAtlas (n := 3) (M := M) hab
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace ↥(univ ×ˢ Icc a b : Set (M × ℝ)) :=
      isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
    let Hc := h.comp (C.inclusionOpen U hU)
    integralTopForm g o (DifferentialForm.pullback f₁ f₁.contMDiff η) -
      integralTopForm g o (DifferentialForm.pullback f₀ f₀.contMDiff η) =
    integralTopForm (C.inducedMetric (g.prod (euclideanMetric (E := ℝ))))
      (C.orientation (timeFirstOrientation g o))
      (DifferentialForm.pullback Hc Hc.contMDiff (DifferentialForm.exteriorDerivative η)) := by
  let C := Topology.cylinderBoundaryAtlas (n := 3) (M := M) hab
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let K := ↥(univ ×ˢ Icc a b : Set (M × ℝ))
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
  let Hc := h.comp (C.inclusionOpen U hU)
  have heq := C.integralTopForm_pullback_sub_eq_of_cylinder hab g o η Hc
  have hupper : Hc ∘ C.cylinderSlice b ⟨hab.le,le_rfl⟩ = f₁ := by
    funext x
    exact h₁ x
  have hlower : Hc ∘ C.cylinderSlice a ⟨le_rfl,hab.le⟩ = f₀ := by
    funext x
    exact h₀ x
  simpa only [hupper,hlower] using heq

end IndexTheory
