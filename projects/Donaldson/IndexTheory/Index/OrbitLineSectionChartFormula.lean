import IndexTheory.Index.OrbitLineSectionEulerLocalization
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OrbitLineSectionChartFormula
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine DifferentialGeometry.Topology
open OrbitLineGlobalThomConstruction OrbitLineSectionEulerLocalization
open OrbitLineLocalThom OrbitLineGlobalClassGluing ComplexLocalThomClass
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
  (n : ℤ) (s : ∀ q : QuotientBase (X := X),Line n q)
  (hs : Continuous (fun q => (⟨q,s q⟩ : TotalSpace ℂ (Line (X := X) n))))
  (e : Bundle.Trivialization Circle (π Circle (Fiber (X := X)))) [MemTrivializationAtlas e]

/-- The section restricted to the literal native chart total space. -/
def chartSection : C(e.baseSet,ChartTotal n e) :=
  ⟨fun q => ⟨⟨q.val,s q.val⟩,q.property⟩,(hs.comp continuous_subtype_val).subtype_mk _⟩

/-- The actual scalar representing the section in the original principal chart. -/
def scalarCoordinate : C(e.baseSet,ℂ) := (coordinate n e).comp (chartSection n s hs e)

 theorem scalarCoordinate_apply (q : e.baseSet) :
    scalarCoordinate n s hs e q = s q.val (e.principalSection q.val) := rfl

/-- Complement of the actual section zero locus on the SAME chart base. -/
def nonzeroChart : Set e.baseSet := {q | s q.val≠0}

omit [MemTrivializationAtlas e] in
theorem chartSection_mapsTo : MapsTo (chartSection n s hs e) (nonzeroChart n s e)
    (puncturedChart n e) := fun _ h => h

 theorem scalarCoordinate_mapsTo : MapsTo (scalarCoordinate n s hs e)
    (nonzeroChart n s e) puncturedPlane :=
  (coordinate_mapsTo n e).comp (chartSection_mapsTo n s hs e)

variable [CompactSpace (QuotientBase (X := X))]

/-- Exact local formula for the genuine zero-locus relative class. The RHS is
the actual scalar section map pulling back the cap-normalized complex-plane
class, with no assumed transversality, local degree or geometric divisor rule. -/
theorem localizedClass_chart_formula :
    integralRelativeCohomologyMap 2 (singularSubspaceInclusion e.baseSet)
        (show MapsTo (singularSubspaceInclusion e.baseSet) (nonzeroChart n s e)
          (zeroLocus n s)ᶜ from fun _ h => h) (localizedClass n s hs) =
      integralRelativeCohomologyMap 2 (scalarCoordinate n s hs e)
        (scalarCoordinate_mapsTo n s hs e) normalizedClass := by
  let b := singularSubspaceInclusion e.baseSet
  let t : C(ChartTotal n e,TotalSpace ℂ (Line (X := X) n)) := ⟨Subtype.val,continuous_subtype_val⟩
  have hb : MapsTo b (nonzeroChart n s e) (zeroLocus n s)ᶜ := fun _ h => h
  have ht : MapsTo t (puncturedChart n e) (OrbitLineEulerPullback.puncturedTotal n) := fun _ h => h
  have h₁ := LinearMap.congr_fun (integralRelativeCohomologyMap_comp 2 b
    (sectionMap n s hs) hb (sectionMap_mapsTo n s hs)) (thomClass n)
  have h₂ := LinearMap.congr_fun (integralRelativeCohomologyMap_comp 2
    (chartSection n s hs e) t (chartSection_mapsTo n s hs e) ht) (thomClass n)
  have h := h₁.symm.trans h₂
  change integralRelativeCohomologyMap 2 b hb (localizedClass n s hs) =
    integralRelativeCohomologyMap 2 (chartSection n s hs e) (chartSection_mapsTo n s hs e)
      (globalRestriction 2 n e.baseSet (thomClass n)) at h
  rw [OrbitLineGlobalThomChartIndependence.thomClass_restrict_chart] at h
  have hc := LinearMap.congr_fun (integralRelativeCohomologyMap_comp 2
    (chartSection n s hs e) (coordinate n e) (chartSection_mapsTo n s hs e)
    (coordinate_mapsTo n e)) normalizedClass
  exact h.trans hc.symm

end IndexTheory.Index.OrbitLineSectionChartFormula
#lint- only unusedArguments simpNF checkType synTaut
