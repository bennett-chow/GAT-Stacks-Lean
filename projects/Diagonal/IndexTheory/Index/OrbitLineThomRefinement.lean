import IndexTheory.Index.OrbitLineContractibleChart

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OrbitLineThomRefinement
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine OrbitLineFiberThom
open DifferentialGeometry.Topology ComplexLocalThomClass OrbitLineContractibleChart
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
  (n : ℤ) (V : Set (QuotientBase (X := X)))

/-- The SAME native total space over a genuine subset of the original quotient. -/
abbrev RefinedTotal := {p : TotalSpace ℂ (Line (X := X) n) // p.proj∈V}
def puncturedRefinement : Set (RefinedTotal n V) := {p | p.val.snd≠0}
def fiberInclusion (q : QuotientBase (X := X)) (hq : q∈V) : C(Line n q,RefinedTotal n V) :=
  ⟨fun s => ⟨⟨q,s⟩,hq⟩,(FiberBundle.continuous_totalSpaceMk ℂ (Line n) q).subtype_mk _⟩
theorem fiberInclusion_mapsTo (q : QuotientBase (X := X)) (hq : q∈V) :
    MapsTo (fiberInclusion n V q hq) ({0}ᶜ : Set (Line n q)) (puncturedRefinement n V) :=
  fun _ hs => hs

variable (e : Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
  [MemTrivializationAtlas e] (hV : V⊆e.baseSet)

def chartInclusion : C(RefinedTotal n V,OrbitLineLocalThom.ChartTotal n e) :=
  ⟨fun p => ⟨p.val,hV p.property⟩,continuous_subtype_val.subtype_mk _⟩
omit [MemTrivializationAtlas e] in
theorem chartInclusion_mapsTo : MapsTo (chartInclusion n V e hV)
    (puncturedRefinement n V) (OrbitLineLocalThom.puncturedChart n e) := fun _ hs => hs

def coordinate : C(RefinedTotal n V,ℂ) :=
  (OrbitLineLocalThom.coordinate n e).comp (chartInclusion n V e hV)
theorem coordinate_mapsTo : MapsTo (coordinate n V e hV) (puncturedRefinement n V) puncturedPlane :=
  (OrbitLineLocalThom.coordinate_mapsTo n e).comp (chartInclusion_mapsTo n V e hV)

/-- Actual restriction of the whole chart class to a genuine base refinement. -/
def localRestriction : integralRelativeCohomology 2 (puncturedRefinement n V) :=
  integralRelativeCohomologyMap 2 (chartInclusion n V e hV) (chartInclusion_mapsTo n V e hV)
    (OrbitLineLocalThom.localClass n e)

theorem localRestriction_fiber (q : QuotientBase (X := X)) (hq : q∈V) :
    integralRelativeCohomologyMap 2 (fiberInclusion n V q hq) (fiberInclusion_mapsTo n V q hq)
      (localRestriction n V e hV)=fiberClass n q := by
  have hc : (chartInclusion n V e hV).comp (fiberInclusion n V q hq)=
      OrbitLineLocalThom.fiberInclusion n e q (hV hq) := rfl
  have h := LinearMap.congr_fun (integralRelativeCohomologyMap_comp 2 (fiberInclusion n V q hq)
    (chartInclusion n V e hV) (fiberInclusion_mapsTo n V q hq)
    (chartInclusion_mapsTo n V e hV)) (OrbitLineLocalThom.localClass n e)
  have h' : integralRelativeCohomologyMap 2 (fiberInclusion n V q hq)
      (fiberInclusion_mapsTo n V q hq) (localRestriction n V e hV)=
      integralRelativeCohomologyMap 2 (OrbitLineLocalThom.fiberInclusion n e q (hV hq))
        (OrbitLineLocalThom.fiberInclusion_mapsTo n e q (hV hq)) (OrbitLineLocalThom.localClass n e) := by
    simpa only [hc,LinearMap.comp_apply,localRestriction] using h.symm
  exact h'.trans (OrbitLineLocalThom.localClass_restrict_fiber n e q (hV hq))

/-- Actual coordinate pullback is bijective on a contractible genuine refinement,
without inventing a new principal atlas or assuming its restriction is in one. -/
theorem coordinate_bijective [ContractibleSpace V] :
    Function.Bijective (integralRelativeCohomologyMap 2 (coordinate n V e hV)
      (coordinate_mapsTo n V e hV)) := by
  let E : RefinedTotal n V ≃ₜ V × ℂ :=
    (trivialization n e).preimageHomeomorph (s := V) hV
  have he (p : RefinedTotal n V) : (E p).2=coordinate n V e hV p :=
    congrArg Prod.snd ((trivialization n e).preimageHomeomorph_apply (s := V) hV p)
  have hp (p : RefinedTotal n V) :
      p∈puncturedRefinement n V ↔ E p∈puncturedProduct V := by
    change p.val.snd≠0 ↔ (E p).2≠0
    rw [he]
    constructor
    · intro hs hz
      apply hs
      exact (evaluation n p.val.proj (e.principalSection p.val.proj)).injective
        (hz.trans (map_zero (evaluation n p.val.proj (e.principalSection p.val.proj))).symm)
    · intro hz hs
      apply hz
      change evaluation n p.val.proj (e.principalSection p.val.proj) p.val.snd=0
      rw [hs,map_zero]
  have hf : MapsTo (toContinuousMap E) (puncturedRefinement n V) (puncturedProduct V) :=
    fun p h => (hp p).mp h
  have hg : MapsTo (toContinuousMap E.symm) (puncturedProduct V) (puncturedRefinement n V) := by
    intro p h
    apply (hp (E.symm p)).mpr
    rwa [E.apply_symm_apply]
  have hE := pairHomeomorph_bijective E _ _ hf hg 2
  have hP := productCoordinate_bijective V
  have hc : (productCoordinate V).comp (toContinuousMap E)=coordinate n V e hV := by
    ext p
    exact he p
  have h := integralRelativeCohomologyMap_comp 2 (toContinuousMap E) (productCoordinate V)
    hf (productCoordinate_mapsTo V)
  have hh := hE.comp hP
  change Function.Bijective ((integralRelativeCohomologyMap 2 (toContinuousMap E) hf).comp
    (integralRelativeCohomologyMap 2 (productCoordinate V) (productCoordinate_mapsTo V))) at hh
  rw [← h] at hh
  simpa only [hc] using hh

include e hV in
theorem fiberRestriction_injective [ContractibleSpace V]
    (q : QuotientBase (X := X)) (hq : q∈V) :
    Function.Injective (integralRelativeCohomologyMap 2
      (fiberInclusion n V q hq) (fiberInclusion_mapsTo n V q hq)) := by
  have hc : (coordinate n V e hV).comp (fiberInclusion n V q hq)=
      toContinuousMap (evaluation n q (e.principalSection q)) := rfl
  have hb : Function.Bijective ((integralRelativeCohomologyMap 2
      (fiberInclusion n V q hq) (fiberInclusion_mapsTo n V q hq)).comp
      (integralRelativeCohomologyMap 2 (coordinate n V e hV) (coordinate_mapsTo n V e hV))) := by
    rw [← integralRelativeCohomologyMap_comp]
    simpa only [hc,evaluationPullback] using evaluationPullback_bijective n q (e.principalSection q)
  exact ((Function.Bijective.of_comp_iff _ (coordinate_bijective n V e hV)).mp hb).injective

/-- Two original principal charts give EQUAL WHOLE relative integral classes on
any occupied CONTRACTIBLE genuine common refinement. No good cover is assumed
and arbitrary noncontractible overlaps/global gluing remain separate. -/
theorem common_refinement_eq [ContractibleSpace V]
    (d : Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
    [MemTrivializationAtlas d] (hW : V⊆d.baseSet)
    (q : QuotientBase (X := X)) (hq : q∈V) :
    localRestriction n V e hV=localRestriction n V d hW := by
  apply fiberRestriction_injective n V e hV q hq
  rw [localRestriction_fiber,localRestriction_fiber]

end IndexTheory.Index.OrbitLineThomRefinement
#lint- only unusedArguments simpNF synTaut
