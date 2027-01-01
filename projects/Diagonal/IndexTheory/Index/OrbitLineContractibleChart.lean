import IndexTheory.Index.OrbitLineLocalThom
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CochainHomotopy
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeCohomologyVanishing

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OrbitLineContractibleChart
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine OrbitLineFiberThom
open DifferentialGeometry.Topology ComplexLocalThomClass

/-- Actual pair homeomorphisms induce bijections of the original relative
integral cohomology, by their literal inverse maps and functoriality. -/
theorem pairHomeomorph_bijective {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (S : Set A) (T : Set B)
    (hf : MapsTo (toContinuousMap e) S T) (hg : MapsTo (toContinuousMap e.symm) T S)
    (k : ℕ) : Function.Bijective (integralRelativeCohomologyMap k (toContinuousMap e) hf) := by
  have hfg : (toContinuousMap e).comp (toContinuousMap e.symm)=ContinuousMap.id B := by
    ext b
    exact e.apply_symm_apply b
  have hgf : (toContinuousMap e.symm).comp (toContinuousMap e)=ContinuousMap.id A := by
    ext a
    exact e.symm_apply_apply a
  have hl := integralRelativeCohomologyMap_comp k (toContinuousMap e.symm) (toContinuousMap e) hg hf
  have hr := integralRelativeCohomologyMap_comp k (toContinuousMap e) (toContinuousMap e.symm) hf hg
  simp only [hfg,integralRelativeCohomologyMap_id] at hl
  simp only [hgf,integralRelativeCohomologyMap_id] at hr
  exact ⟨(show Function.LeftInverse
    (integralRelativeCohomologyMap k (toContinuousMap e.symm) hg)
    (integralRelativeCohomologyMap k (toContinuousMap e) hf) from
      fun a => (LinearMap.congr_fun hl a).symm).injective,
    (show Function.RightInverse
    (integralRelativeCohomologyMap k (toContinuousMap e.symm) hg)
    (integralRelativeCohomologyMap k (toContinuousMap e) hf) from
      fun a => (LinearMap.congr_fun hr a).symm).surjective⟩

variable (B : Type) [TopologicalSpace B]
def puncturedProduct : Set (B × ℂ) := {p | p.2∈puncturedPlane}
def productCoordinate : C(B × ℂ,ℂ) := ⟨Prod.snd,continuous_snd⟩
theorem productCoordinate_mapsTo : MapsTo (productCoordinate B) (puncturedProduct B) puncturedPlane :=
  fun _ hs => hs

def puncturedProductHomeomorph : puncturedProduct B ≃ₜ B × puncturedPlane where
  toFun p := (p.val.1,⟨p.val.2,p.property⟩)
  invFun p := ⟨(p.1,p.2.val),p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- A contractible actual base makes fiber-coordinate pullback an isomorphism
in relative integral H². The proof uses the original connecting maps and actual
punctured-space homotopy equivalence, not an assumed Thom theorem. -/
theorem productCoordinate_bijective [ContractibleSpace B] :
    Function.Bijective (integralRelativeCohomologyMap 2 (productCoordinate B)
      (productCoordinate_mapsTo B)) := by
  obtain ⟨hB⟩ := ContractibleSpace.hequiv_unit B
  let e := (puncturedProductHomeomorph B).toHomotopyEquiv.trans
    ((hB.prodCongr (ContinuousMap.HomotopyEquiv.refl puncturedPlane)).trans
      (Homeomorph.uniqueProd Unit puncturedPlane).toHomotopyEquiv)
  have he : (⟨e,e.continuous⟩ : C(puncturedProduct B,puncturedPlane))=
      singularPairRestriction (productCoordinate B) (productCoordinate_mapsTo B) := by
    ext p
    rfl
  have hb := integralSingularCohomologyMap_bijective_of_homotopyEquiv e 1
  rw [he] at hb
  have hc := integralRelativeCohomologyConnecting_bijective_of_contractibleSpace
    1 (by decide) (puncturedPlane)
  have hd := integralRelativeCohomologyConnecting_bijective_of_contractibleSpace
    1 (by decide) (puncturedProduct B)
  apply (Function.Bijective.of_comp_iff _ hc).mp
  change Function.Bijective ((integralRelativeCohomologyMap 2 (productCoordinate B)
    (productCoordinate_mapsTo B)).comp (integralRelativeCohomologyConnecting 1 puncturedPlane))
  rw [integralRelativeCohomologyConnecting_natural]
  exact hd.comp hb

variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
  (n : ℤ) (e : Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
  [MemTrivializationAtlas e]

/-- The pinned native trivialization identifies the SAME actual chart total
space with its actual base set times C. -/
def chartHomeomorph : OrbitLineLocalThom.ChartTotal n e ≃ₜ e.baseSet × ℂ :=
  (trivialization n e).preimageHomeomorph (s := e.baseSet) (fun _ h => h)

theorem chartHomeomorph_coordinate (p : OrbitLineLocalThom.ChartTotal n e) :
    (chartHomeomorph n e p).2=OrbitLineLocalThom.coordinate n e p := by
  exact congrArg Prod.snd ((trivialization n e).preimageHomeomorph_apply
    (s := e.baseSet) (fun _ h => h) p)

theorem chartHomeomorph_punctured (p : OrbitLineLocalThom.ChartTotal n e) :
    p∈OrbitLineLocalThom.puncturedChart n e ↔ chartHomeomorph n e p∈puncturedProduct e.baseSet := by
  change p.val.snd≠0 ↔ (chartHomeomorph n e p).2≠0
  rw [chartHomeomorph_coordinate]
  constructor
  · intro hp h
    apply hp
    exact (evaluation n p.val.proj (e.principalSection p.val.proj)).injective
      (h.trans (map_zero (evaluation n p.val.proj (e.principalSection p.val.proj))).symm)
  · intro hp h
    apply hp
    change evaluation n p.val.proj (e.principalSection p.val.proj) p.val.snd=0
    rw [h,map_zero]

/-- On a CONTRACTIBLE actual principal-chart base, the local coordinate induces
an isomorphism of genuine relative integral H² groups. Contractibility remains
explicit; no finite good-cover or global gluing producer is assumed. -/
theorem coordinate_bijective [ContractibleSpace e.baseSet] :
    Function.Bijective (integralRelativeCohomologyMap 2 (OrbitLineLocalThom.coordinate n e)
      (OrbitLineLocalThom.coordinate_mapsTo n e)) := by
  let E := chartHomeomorph n e
  have hf : MapsTo (toContinuousMap E) (OrbitLineLocalThom.puncturedChart n e)
      (puncturedProduct e.baseSet) := fun p hp => (chartHomeomorph_punctured n e p).mp hp
  have hg : MapsTo (toContinuousMap E.symm) (puncturedProduct e.baseSet)
      (OrbitLineLocalThom.puncturedChart n e) := by
    intro p hp
    apply (chartHomeomorph_punctured n e (E.symm p)).mpr
    change E (E.symm p)∈_
    rwa [E.apply_symm_apply]
  have hE := pairHomeomorph_bijective E _ _ hf hg 2
  have hp := productCoordinate_bijective e.baseSet
  have hc : (productCoordinate e.baseSet).comp (toContinuousMap E)=
      OrbitLineLocalThom.coordinate n e := by
    ext p
    exact chartHomeomorph_coordinate n e p
  have h := integralRelativeCohomologyMap_comp 2 (toContinuousMap E)
    (productCoordinate e.baseSet) hf (productCoordinate_mapsTo e.baseSet)
  have hh := hE.comp hp
  change Function.Bijective ((integralRelativeCohomologyMap 2 (toContinuousMap E) hf).comp
    (integralRelativeCohomologyMap 2 (productCoordinate e.baseSet) (productCoordinate_mapsTo e.baseSet))) at hh
  rw [← h] at hh
  simpa only [hc] using hh

/-- Normalization on one genuine fiber determines the entire local class when
the actual chart base is contractible. -/
theorem localClass_unique [ContractibleSpace e.baseSet]
    (q : QuotientBase (X := X)) (hq : q∈e.baseSet)
    (τ : integralRelativeCohomology 2 (OrbitLineLocalThom.puncturedChart n e))
    (hτ : integralRelativeCohomologyMap 2 (OrbitLineLocalThom.fiberInclusion n e q hq)
      (OrbitLineLocalThom.fiberInclusion_mapsTo n e q hq) τ=fiberClass n q) :
    τ=OrbitLineLocalThom.localClass n e := by
  have hc : (OrbitLineLocalThom.coordinate n e).comp
      (OrbitLineLocalThom.fiberInclusion n e q hq)=
      toContinuousMap (evaluation n q (e.principalSection q)) := rfl
  have hb : Function.Bijective ((integralRelativeCohomologyMap 2
      (OrbitLineLocalThom.fiberInclusion n e q hq)
      (OrbitLineLocalThom.fiberInclusion_mapsTo n e q hq)).comp
      (integralRelativeCohomologyMap 2 (OrbitLineLocalThom.coordinate n e)
        (OrbitLineLocalThom.coordinate_mapsTo n e))) := by
    rw [← integralRelativeCohomologyMap_comp]
    simpa only [hc,evaluationPullback] using
      evaluationPullback_bijective n q (e.principalSection q)
  have hi := ((Function.Bijective.of_comp_iff _ (coordinate_bijective n e)).mp hb).injective
  apply hi
  exact hτ.trans (OrbitLineLocalThom.localClass_restrict_fiber n e q hq).symm

end IndexTheory.Index.OrbitLineContractibleChart
#lint- only unusedArguments simpNF synTaut
