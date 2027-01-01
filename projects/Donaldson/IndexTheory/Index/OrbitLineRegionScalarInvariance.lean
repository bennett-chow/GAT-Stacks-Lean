import IndexTheory.Index.OrbitLineWholeOverlapThom
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OrbitLineRegionScalarInvariance
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine DifferentialGeometry.Topology
open OrbitLineRegionCohomology OrbitLineFiniteClassUniqueness OrbitLineThomRefinement
open OrbitLineMayerVietoris IntegralRelativeMayerVietoris ComplexLocalThomClass
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]

/-- Any actual coordinate differing by an arbitrary continuous nonzero base
scalar gives the SAME original chart class on the ENTIRE open refinement.
The scalar need not admit a global logarithm or null-homotopy. -/
theorem coordinate_class_invariant (n : ℤ)
    (e : Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
    [MemTrivializationAtlas e] (V : Set (QuotientBase (X := X)))
    (hV : IsOpen V) (he : V ⊆ e.baseSet)
    (g : QuotientBase (X := X) → ℂ) (hg : ContinuousOn g V) (hgn : ∀ q ∈ V, g q ≠ 0)
    (F : C(RefinedTotal n V,ℂ)) (hF : MapsTo F (puncturedRefinement n V) puncturedPlane)
    (hcoord : ∀ p, F p = g p.val.proj * coordinate n V e he p) :
    integralRelativeCohomologyMap 2 F hF normalizedClass =
      restriction 2 n e.baseSet V he (OrbitLineLocalThom.localClass n e) := by
  classical
  let U : Fin 4 → Set (QuotientBase (X := X)) := fun i =>
    V ∩ g ⁻¹' ComplexFourConvexCover.region i
  have hU (i : Fin 4) : IsOpen (U i) :=
    hg.isOpen_inter_preimage hV (ComplexFourConvexCover.region_open i)
  have hsub (i : Fin 4) : U i ⊆ e.baseSet := fun _ h => he h.1
  have hcover : unionSet U Finset.univ = V := by
    ext q
    constructor
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      obtain ⟨_,hi⟩ := mem_iUnion.mp hi
      exact hi.1
    · intro hq
      obtain ⟨i,hi⟩ := ComplexFourConvexCover.exists_region (g q) (hgn q hq)
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_univ i,⟨hq,hi⟩⟩⟩
  have hdetect := finite_detect n U hU (fun _ => e) hsub Finset.univ
  rw [hcover] at hdetect
  apply hdetect
  intro i _hi hUi
  let inc : C(RefinedTotal n (U i),RefinedTotal n V) :=
    ⟨fun p => ⟨p.val,hUi p.property⟩,continuous_subtype_val.subtype_mk _⟩
  have hinc : MapsTo inc (puncturedRefinement n (U i)) (puncturedRefinement n V) :=
    fun _ hp => hp
  have hpull := LinearMap.congr_fun (integralRelativeCohomologyMap_comp 2 inc F hinc hF)
    normalizedClass
  change integralRelativeCohomologyMap 2 (F.comp inc) _ normalizedClass =
    restriction 2 n V (U i) hUi (integralRelativeCohomologyMap 2 F hF normalizedClass) at hpull
  rw [← hpull,← LinearMap.comp_apply,restriction_comp,
    OrbitLineConvexTransitionThom.restriction_eq_coordinate]
  let a : C(RefinedTotal n (U i),ℂ) := ⟨fun p => g p.val.proj,
    hg.comp_continuous ((FiberBundle.continuous_proj ℂ (Line (X := X) n)).comp
      continuous_subtype_val) (fun p => hUi p.property)⟩
  have hfi : F.comp inc = a * coordinate n (U i) e (hUi.trans he) := by
    ext p
    exact hcoord (inc p)
  have h := ComplexConvexScalarPullback.normalized_invariant (puncturedRefinement n (U i))
    (coordinate n (U i) e (hUi.trans he)) (coordinate_mapsTo n (U i) e (hUi.trans he)) a
    (ComplexFourConvexCover.region i) (ComplexFourConvexCover.region_convex i)
    (ComplexFourConvexCover.zero_not_mem i) (fun p => p.property.2)
    (ComplexFourConvexCover.center i) (ComplexFourConvexCover.center_mem i)
  change integralRelativeCohomologyMap 2 (F.comp inc) (hF.comp hinc) normalizedClass =
    integralRelativeCohomologyMap 2 (coordinate n (U i) e (hUi.trans he))
      (coordinate_mapsTo n (U i) e (hUi.trans he)) normalizedClass
  have hm : ∀ (f₁ f₂ : C(RefinedTotal n (U i),ℂ))
      (hf₁ : MapsTo f₁ (puncturedRefinement n (U i)) puncturedPlane)
      (hf₂ : MapsTo f₂ (puncturedRefinement n (U i)) puncturedPlane), f₁ = f₂ →
      integralRelativeCohomologyMap 2 f₁ hf₁ = integralRelativeCohomologyMap 2 f₂ hf₂ := by
    intro f₁ f₂ hf₁ hf₂ heq
    subst f₂
    rfl
  exact (LinearMap.congr_fun (hm _ _ (hF.comp hinc) _ hfi) normalizedClass).trans h

end IndexTheory.Index.OrbitLineRegionScalarInvariance
#lint- only unusedArguments simpNF checkType synTaut
