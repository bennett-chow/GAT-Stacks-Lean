import IndexTheory.Index.OrbitLineRegionScalarInvariance
import IndexTheory.Index.OrbitLineConstructedEulerClass
import DifferentialGeometry.Bundle.Homotopy
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OrbitLineGlobalScalarInvariance
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine DifferentialGeometry.Topology
open OrbitLineGlobalClassGluing OrbitLineGlobalThomConstruction OrbitLineThomRefinement
open OrbitLineSmallPair OrbitLineMayerVietoris
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
  (n : ℤ) (c : C(QuotientBase (X := X),ℂ))

/-- Actual continuous scalar multiplication on the original native total space. -/
def totalMap : C(NativeTotal (X := X) n,NativeTotal (X := X) n) :=
  ⟨fun p => ⟨p.proj,c p.proj • p.snd⟩,
    VectorBundle.continuous_totalSpace_smul.comp
      ((c.continuous.comp (FiberBundle.continuous_proj ℂ (Line (X := X) n))).prodMk continuous_id)⟩

theorem totalMap_mapsTo (hc : ∀ q, c q ≠ 0) :
    MapsTo (totalMap n c) (puncturedTotal (X := X) n) (puncturedTotal (X := X) n) := by
  intro p hp
  exact smul_ne_zero (hc p.proj) hp

/-- Actual restriction of this SAME map to each original base region. -/
def regionMap (V : Set (QuotientBase (X := X))) : C(RefinedTotal n V,RefinedTotal n V) :=
  ⟨fun p => ⟨totalMap n c p.val,p.property⟩,
    ((totalMap n c).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem regionMap_mapsTo (hc : ∀ q, c q ≠ 0) (V : Set (QuotientBase (X := X))) :
    MapsTo (regionMap n c V) (puncturedRefinement n V) (puncturedRefinement n V) :=
  fun _ hp => totalMap_mapsTo n c hc hp

/-- Original class restriction commutes with the SAME scalar total-space map. -/
theorem restriction_pullback (hc : ∀ q, c q ≠ 0) (V : Set (QuotientBase (X := X)))
    (τ : integralRelativeCohomology 2 (puncturedTotal (X := X) n)) :
    globalRestriction 2 n V (integralRelativeCohomologyMap 2 (totalMap n c)
      (totalMap_mapsTo n c hc) τ) =
      integralRelativeCohomologyMap 2 (regionMap n c V) (regionMap_mapsTo n c hc V)
        (globalRestriction 2 n V τ) := by
  let j := singularSubspaceInclusion (totalSet n V)
  have hj : MapsTo j (puncturedRefinement n V) (puncturedTotal n) := fun _ h => h
  have h₁ := LinearMap.congr_fun (integralRelativeCohomologyMap_comp 2 j (totalMap n c)
    hj (totalMap_mapsTo n c hc)) τ
  have h₂ := LinearMap.congr_fun (integralRelativeCohomologyMap_comp 2 (regionMap n c V) j
    (regionMap_mapsTo n c hc V) hj) τ
  exact h₁.symm.trans h₂

/-- Arbitrary continuous nonzero complex frame rescaling preserves the WHOLE
constructed original global Thom class. No logarithm or global scalar
null-homotopy is assumed. -/
theorem thomClass_invariant [CompactSpace (QuotientBase (X := X))]
    (hc : ∀ q, c q ≠ 0) :
    integralRelativeCohomologyMap 2 (totalMap n c) (totalMap_mapsTo n c hc) (thomClass n) =
      thomClass n := by
  apply OrbitLineConstructedEulerClass.thomClass_eq_of_chart_restrictions n
  intro q
  let e := trivializationAt Circle (Fiber (X := X)) q
  rw [restriction_pullback n c hc,thomClass_canonical_restriction]
  let F := (OrbitLineLocalThom.coordinate n e).comp (regionMap n c e.baseSet)
  have hF := (OrbitLineLocalThom.coordinate_mapsTo n e).comp (regionMap_mapsTo n c hc e.baseSet)
  have hpull := LinearMap.congr_fun (integralRelativeCohomologyMap_comp 2
    (regionMap n c e.baseSet) (OrbitLineLocalThom.coordinate n e)
    (regionMap_mapsTo n c hc e.baseSet) (OrbitLineLocalThom.coordinate_mapsTo n e))
    ComplexLocalThomClass.normalizedClass
  have hinv := OrbitLineRegionScalarInvariance.coordinate_class_invariant n e e.baseSet
    e.open_baseSet Subset.rfl c c.continuous.continuousOn (fun q _ => hc q) F hF
    (fun p => (evaluation n p.val.proj (e.principalSection p.val.proj)).map_smulₛₗ
      (c p.val.proj) p.val.snd)
  rw [OrbitLineRegionCohomology.restriction_id,LinearMap.id_apply] at hinv
  exact hpull.symm.trans hinv

end IndexTheory.Index.OrbitLineGlobalScalarInvariance
#lint- only unusedArguments simpNF checkType synTaut
