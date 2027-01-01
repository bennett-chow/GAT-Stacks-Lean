import IndexTheory.Index.PhysicalLineTransitionSmooth

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.PhysicalLineCoordinateChange
open Set Topology Bundle OrbitPrincipalFiber
variable {A E : Type*} [NormedAddCommGroup A]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  (S : Set (A × E)) (u : E) [act : MulAction Circle S] [ContinuousSMul Circle S]
  (ha : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle u z x.val)
  (hn : ∀ x : S, u+x.val.2≠0)

/-- All genuine physical phase charts belong to the constructed principal
atlas; this instance chooses no additional cover or local sections. -/
theorem chart_mem (ℓ : E →L[ℂ] ℂ) :
    let := PhysicalPrincipalBundle.fiberBundle S u ha hn
    MemTrivializationAtlas (CircleCoordinateLine.principalChart
      (PhysicalPrincipalBundle.coordinate S u)
      (PhysicalPrincipalBundle.coordinate_equivariant S u ha) ℓ) :=
  CircleCoordinateLine.principalChart_memAtlas (PhysicalPrincipalBundle.coordinate S u)
    (PhysicalPrincipalBundle.coordinate_equivariant S u ha)
    (PhysicalPrincipalBundle.coordinate_cover S u hn) ℓ

/-- The native weight-one complex-linear coordinate change is multiplication
by the actual ambient smooth phase formula. All bundle and atlas instances are
constructed from physical nonzero spinors, not supplied as extra hypotheses. -/
theorem actual_coordChange (ℓ m : E →L[ℂ] ℂ) (x : S)
    (hℓ : ℓ (u+x.val.2)≠0) (hm : m (u+x.val.2)≠0) (a : ℂ) :
    let := PhysicalPrincipalBundle.freeAction S u ha hn
    let := PhysicalPrincipalBundle.fiberBundle S u ha hn
    let := PhysicalPrincipalBundle.principalBundle S u ha hn
    let := fun i => chart_mem S u ha hn i
    (Bundle.Trivialization.coordChangeL ℂ
      (CircleCoordinateLine.lineChart (PhysicalPrincipalBundle.coordinate S u)
        (PhysicalPrincipalBundle.coordinate_equivariant S u ha) 1 ℓ)
      (CircleCoordinateLine.lineChart (PhysicalPrincipalBundle.coordinate S u)
        (PhysicalPrincipalBundle.coordinate_equivariant S u ha) 1 m)
      (projection x)) a=PhysicalLineTransitionSmooth.coefficient u ℓ m x.val*a := by
  dsimp only
  let := PhysicalPrincipalBundle.freeAction S u ha hn
  let := PhysicalPrincipalBundle.fiberBundle S u ha hn
  let := PhysicalPrincipalBundle.principalBundle S u ha hn
  let := fun i => chart_mem S u ha hn i
  have h := CircleCoordinateLine.coordChange (PhysicalPrincipalBundle.coordinate S u)
    (PhysicalPrincipalBundle.coordinate_equivariant S u ha) 1 ℓ m (projection x)
    ⟨(CircleCoordinatePrincipal.projection_mem_chartDomain _
      (PhysicalPrincipalBundle.coordinate_equivariant S u ha) ℓ x).mpr hℓ,
     (CircleCoordinatePrincipal.projection_mem_chartDomain _
      (PhysicalPrincipalBundle.coordinate_equivariant S u ha) m x).mpr hm⟩ a
  simpa only [zpow_one,PhysicalLineTransitionSmooth.transition_projection S u ha ℓ m x hℓ hm]
    using h

end IndexTheory.Index.PhysicalLineCoordinateChange
#lint- only unusedArguments simpNF synTaut
