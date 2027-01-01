import IndexTheory.Index.SameWitnessWeightOneLink
import IndexTheory.Index.OriginalSameGraphRetainedContract
import IndexTheory.Index.RetainedPhysicalQuotient

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.SameWitnessOriginalSphere
open Set Metric Topology
open OriginalProductCircleAction ReducibleEquationRecenter SplitSubmersionLevelSet
open RecenterSolutionQuotient RetainedPhysicalQuotient EquivariantRadialLink LocalGraphExcision
open IndexTheory.Donaldson.ComplexProjectiveLink (UnitSphere)
variable {P E F Z W : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedSpace ℝ W]

/-- The SAME selected graph gives an injective equivariant sphere map into the
literal original retained ambient set. Its image is the ENTIRE original
upstairs frontier, not a smaller patch or a separately selected projective model. -/
theorem exists_original_sphere_map
    (G : P × E → F) (f1 : P × E → Z) (p : P) (u : E) (η : Z)
    (R : F × Z →L[ℝ] P × E)
    (hR : (fderiv ℝ (equation G f1 p u η) 0).comp R=ContinuousLinearMap.id ℝ (F × Z))
    (heq : ∀ z x, equation G f1 p u η (fixedFirst P E z x)=fixedSecond F Z z (equation G f1 p u η x))
    {ε δ : ℝ} {φ : (fderiv ℝ (equation G f1 p u η) 0).ker → P × E}
    (hw : SameGraphRetainedContract.Witness (W := W) (equation G f1 p u η) Set.univ R hR
      (fixedFirst P E) (fixedSecond F Z) heq ε δ φ)
    (hf : DifferentiableAt ℝ (equation G f1 p u η) 0)
    (hReq : ∀ z y, R (fixedSecond F Z z y)=fixedFirst P E z (R y))
    (eK : W ≃ₗᵢ[ℝ] (fderiv ℝ (equation G f1 p u η) 0).ker)
    (hweight : ∀ (z : Circle) (v : W), (eK (z • v) : P × E)=fixedFirst P E z (eK v))
    {r : ℝ} (hr : 0<r) (hrε : r<ε) :
    let f := equation G f1 p u η
    let π := kernelProjection (fderiv ℝ f 0) R hR
    let eS := solutionHomeomorph G f1 p u η
    let T := eS '' exterior f π δ r
    let S := ambientRetained T
    ∃ h : C(UnitSphere W,S), Function.Injective h ∧
      (∀ (z : Circle) x, (h (z • x)).val=UniversalCircle4.shiftCircle u z (h x).val) ∧
      range h={x : S | retainedInclusion T x ∈ frontier T} := by
  let f := equation G f1 p u η
  let π := kernelProjection (fderiv ℝ f 0) R hR
  let eS := solutionHomeomorph G f1 p u η
  let T := eS '' exterior f π δ r
  let S := ambientRetained T
  obtain ⟨e,he⟩ := SameWitnessWeightOneLink.same_witness_link hw hf hReq eK hweight hr hrε
  have ht (v : UnitSphere W) : (⟨(e v).val,(e v).property.2.1⟩ : {x | f x=0}) ∈ exterior f π δ r := by
    change ¬((e v).val ∈ ball 0 δ ∧ ‖π (e v).val‖<r)
    intro hv
    have hn : ‖π (e v).val‖=r := (e v).property.2.2
    rw [hn] at hv
    exact (lt_irrefl r) hv.2
  let h : C(UnitSphere W,S) :=
    ⟨fun v => ⟨(eS ⟨(e v).val,(e v).property.2.1⟩).val,
      ⟨eS ⟨(e v).val,(e v).property.2.1⟩,⟨⟨(e v).val,(e v).property.2.1⟩,ht v,rfl⟩,rfl⟩⟩,
      (continuous_subtype_val.comp (eS.continuous.comp
        ((continuous_subtype_val.comp e.continuous).subtype_mk _))).subtype_mk _⟩
  have hfront := (hw.2.2.2.2.1 r hr hrε).2.1
  change frontier (exterior f π δ r)={x : {x | f x=0} | x.val ∈ ball 0 δ ∧ ‖π x.val‖=r} at hfront
  refine ⟨h,?_,?_,?_⟩
  · intro v w hvw
    apply e.injective
    apply Subtype.ext
    apply (ReducibleCompactExcision.recenterHomeomorph p u).injective
    exact congrArg Subtype.val hvw
  · intro z v
    change recenter p u (e (z • v)).val=UniversalCircle4.shiftCircle u z (recenter p u (e v).val)
    rw [he]
    exact recenter_circle p u z (e v).val
  · ext x
    constructor
    · rintro ⟨v,rfl⟩
      rw [← eS.image_frontier]
      refine ⟨⟨(e v).val,(e v).property.2.1⟩,?_,?_⟩
      · rw [hfront]
        exact ⟨(e v).property.1,(e v).property.2.2⟩
      · apply Subtype.ext
        rfl
    · intro hx
      change retainedInclusion T x ∈ frontier (eS '' exterior f π δ r) at hx
      rw [← eS.image_frontier] at hx
      obtain ⟨y,hy,hyx⟩ := hx
      rw [hfront] at hy
      let yR : radialLink f π δ r := ⟨y.val,hy.1,y.property,hy.2⟩
      obtain ⟨v,hv⟩ := e.surjective yR
      refine ⟨v,?_⟩
      apply Subtype.ext
      change (eS ⟨(e v).val,(e v).property.2.1⟩).val=x.val
      have hv' : (⟨(e v).val,(e v).property.2.1⟩ : {x | f x=0})=y :=
        Subtype.ext (congrArg (fun z : radialLink f π δ r => z.val) hv)
      rw [hv']
      exact congrArg Subtype.val hyx

end IndexTheory.Index.SameWitnessOriginalSphere
#lint- only unusedArguments simpNF synTaut
