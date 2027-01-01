import IndexTheory.Index.OrbitExcisionFrontier
import IndexTheory.Index.EquivariantExcisionGraph
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ZeroSetCircleExcision
open Set Metric Topology
open SplitSubmersionLevelSet EquivariantImplicitGraph EquivariantRadialLink
open LocalGraphExcision EquivariantExcisionGraph
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The genuine ambient linear Circle action restricted to the full zero set. -/
abbrev zeroAction (f : E → F)
    (U : Circle →* E ≃ₗᵢ[ℝ] E) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ z x, f (U z x)=V z (f x)) : MulAction Circle {x : E // f x=0} :=
  ambientCircleAction U {x | f x=0} (fun z x hx => by
    change f (U z x)=0
    rw [heq,hx,map_zero])

/-- Actual joint continuity and compactness give compact Hausdorff topology of
the full zero-set orbit quotient, with reducible fixed points included. -/
theorem compact_zero_quotient (f : E → F)
    (U : Circle →* E ≃ₗᵢ[ℝ] E) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ z x, f (U z x)=V z (f x))
    (hU : Continuous (fun p : Circle × E => U p.1 p.2))
    (hc : IsCompact {x : E | f x=0}) :
    letI a := zeroAction f U V heq
    ContinuousSMul Circle {x : E // f x=0} ∧
    CompactSpace (UniversalCircleQuotient4.orbitQuotient a) ∧
    T2Space (UniversalCircleQuotient4.orbitQuotient a) := by
  let a := zeroAction f U V heq
  let : CompactSpace {x : E // f x=0} := isCompact_iff_compactSpace.mp hc
  have hcont : ContinuousSMul Circle {x : E // f x=0} := by
    constructor
    apply Continuous.subtype_mk
    exact hU.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  let := hcont
  have hp : ProperSMul Circle {x : E // f x=0} := by
    constructor
    exact isProperMap_of_comp_of_t2 (continuous_smul.prodMk continuous_snd)
      continuous_snd isProperMap_snd_of_compactSpace
  let := hp
  exact ⟨hcont,inferInstance,inferInstance⟩

/-- The actual kernel-projection norm and the actual ambient recovery ball are
both invariant. Thus the deleted graph ball is a saturated subset of the full
zero set, with no assumed invariant chart. -/
theorem zeroBall_invariant (f : E → F) (hd : DifferentiableAt ℝ f 0)
    (R : F →L[ℝ] E)
    (hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ F)
    (U : Circle →* E ≃ₗᵢ[ℝ] E) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ z x, f (U z x)=V z (f x))
    (hReq : ∀ z y, R (V z y)=U z (R y)) (δ r : ℝ) :
    letI := zeroAction f U V heq
    ∀ (z : Circle) (x : {x : E // f x=0}),
      z • x ∈ zeroBall f (kernelProjection (fderiv ℝ f 0) R hR) δ r ↔
        x ∈ zeroBall f (kernelProjection (fderiv ℝ f 0) R hR) δ r := by
  let a := zeroAction f U V heq
  let D := fderiv ℝ f 0
  let P := kernelProjection D R hR
  have hD := fderiv_equivariant_at_zero hd U V heq
  intro z x
  change (U z x.val ∈ ball 0 δ ∧ ‖P (U z x.val)‖ < r) ↔
    (x.val ∈ ball 0 δ ∧ ‖P x.val‖ < r)
  rw [kernelProjection_equivariant D R hR U V hD hReq,
    (kernelAction D U V hD z).norm_map]
  simp only [mem_ball_zero_iff,(U z).norm_map,P]

/-- Flatten the literal radial subset of the full zero set into the same
ambient nonlinear link, retaining both subtype topologies. -/
def radialLinkInZeroHomeomorph {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (f : E → F) (P : E →L[ℝ] K) (δ r : ℝ) :
    {x : {x : E // f x=0} | x.val ∈ ball 0 δ ∧ ‖P x.val‖=r} ≃ₜ
      radialLink f P δ r where
  toFun x := ⟨x.val.val,⟨x.property.1,x.val.property,x.property.2⟩⟩
  invFun y := ⟨⟨y.val,y.property.2.1⟩,⟨y.property.1,y.property.2.2⟩⟩
  left_inv x := by rfl
  right_inv y := by rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Use the proved entire-frontier equality to identify its actual topology
with the genuine radial link. -/
abbrev frontierLinkHomeomorph {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (f : E → F) (P : E →L[ℝ] K) (δ r : ℝ)
    (hfront : frontier (exterior f P δ r)=
      {x : {x : E // f x=0} | x.val ∈ ball 0 δ ∧ ‖P x.val‖=r}) :
    frontier (exterior f P δ r) ≃ₜ radialLink f P δ r :=
  (Homeomorph.setCongr hfront).trans (radialLinkInZeroHomeomorph f P δ r)

/-- The actual projective radial link is the ENTIRE frontier of the retained
subset in the global zero-set quotient. This identifies the topology, including
rank one, without asserting an oriented smooth boundary or its fundamental class. -/
theorem quotient_frontier_projective
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (f : E → F) (hd : DifferentiableAt ℝ f 0)
    (R : F →L[ℝ] E)
    (hR : (fderiv ℝ f 0).comp R=ContinuousLinearMap.id ℝ F)
    (U : Circle →* E ≃ₗᵢ[ℝ] E) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ z x, f (U z x)=V z (f x))
    (hReq : ∀ z y, R (V z y)=U z (R y))
    (hU : Continuous (fun p : Circle × E => U p.1 p.2))
    (hc : IsCompact {x : E | f x=0}) (δ r : ℝ)
    (hfront : frontier (exterior f (kernelProjection (fderiv ℝ f 0) R hR) δ r)=
      {x : {x : E // f x=0} | x.val ∈ ball 0 δ ∧
        ‖kernelProjection (fderiv ℝ f 0) R hR x.val‖=r})
    (hlink : Nonempty (Quotient (ambientOrbitSetoid U
      (radialLink f (kernelProjection (fderiv ℝ f 0) R hR) δ r)) ≃ₜ
        Projectivization ℂ W)) :
    letI := zeroAction f U V heq
    IsCompact (Quotient.mk (MulAction.orbitRel Circle {x : E // f x=0}) ''
      exterior f (kernelProjection (fderiv ℝ f 0) R hR) δ r) ∧
    Nonempty
      (frontier (Quotient.mk (MulAction.orbitRel Circle {x : E // f x=0}) ''
        exterior f (kernelProjection (fderiv ℝ f 0) R hR) δ r) ≃ₜ Projectivization ℂ W) := by
  let a := zeroAction f U V heq
  let X := {x : E // f x=0}
  let P := kernelProjection (fderiv ℝ f 0) R hR
  let O := zeroBall f P δ r
  let := (compact_zero_quotient f U V heq hU hc).1
  let := (compact_zero_quotient f U V heq hU hc).2.2
  let : CompactSpace X := isCompact_iff_compactSpace.mp hc
  have hO := zeroBall_invariant f hd R hR U V heq hReq δ r
  have hopen := isOpen_zeroBall f P P.continuous δ r
  have hout := OrbitExcisionFrontier.compact_excision_frontier O hO hopen
  refine ⟨hout.1,?_⟩
  let aF := CompactCircleSolutionQuotient.invariantSetAction (frontier O)
    (fun z x => z • x) (one_smul Circle) mul_smul
    (OrbitExcisionFrontier.frontier_invariant O hO)
  obtain ⟨eQ⟩ := OrbitExcisionFrontier.exists_frontier_quotient_homeomorph O hO
    isClosed_frontier.isCompact
  let e : frontier O ≃ₜ radialLink f P δ r :=
    (Homeomorph.setCongr (frontier_compl O).symm).trans
      (frontierLinkHomeomorph f P δ r hfront)
  have hrel : ∀ x y : frontier O, MulAction.orbitRel Circle (frontier O) x y ↔
      ambientOrbitSetoid U (radialLink f P δ r) (e x) (e y) := by
    intro x y
    change (∃ z : Circle, z • y=x) ↔ ∃ z : Circle, U z y.val.val=x.val.val
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨z,congrArg (fun x : frontier O => x.val.val) hz⟩
    · rintro ⟨z,hz⟩
      exact ⟨z,Subtype.ext (Subtype.ext hz)⟩
  let eL := Homeomorph.Quotient.congr e hrel
  have hboundary : frontier (Quotient.mk (MulAction.orbitRel Circle X) '' exterior f P δ r)=
      frontier (Quotient.mk (MulAction.orbitRel Circle X) '' O) := by
    change frontier (Quotient.mk (MulAction.orbitRel Circle X) '' Oᶜ)=_
    rw [OrbitExcisionFrontier.image_complement_invariant O hO,frontier_compl]
  obtain ⟨eP⟩ := hlink
  exact ⟨(Homeomorph.setCongr hboundary).trans (eQ.symm.trans (eL.trans eP))⟩
end IndexTheory.Index.ZeroSetCircleExcision
#lint- only unusedArguments simpNF synTaut
