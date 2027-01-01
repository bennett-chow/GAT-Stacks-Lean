import IndexTheory.Index.OrbitAssociatedQuotient

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OrbitAssociatedQuotientTopology
open Set Topology Bundle
open OrbitPrincipalFiber OrbitAssociatedLine OrbitAssociatedQuotient
open IndexTheory.Donaldson.ComplexHopfAtlas (circleCharacter continuous_character_action)
variable {X : Type*} [TopologicalSpace X] [MulAction Circle X] [IsCancelSMul Circle X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]

/-- The pair topology is precisely the original product topology. Consequently
AssociatedQuotient receives the ordinary quotient topology of that product. -/
instance pairTopology (n : ℤ) : TopologicalSpace (Pair X n) := inferInstanceAs (TopologicalSpace (X × ℂ))

/-- Exact local coordinates of a diagonal orbit representative. -/
theorem classOf_chart (n : ℤ) (e : Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
    [MemTrivializationAtlas e] (p : Pair X n) (hp : projection p.1 ∈ e.baseSet) :
    OrbitAssociatedLine.trivialization n e (classOf n p)=
      (projection p.1,((((e (totalHomeomorph.symm p.1)).2)⁻¹:Circle):ℂ)^n*p.2) := by
  apply Prod.ext
  · rfl
  · change (((e.principalSection (projection p.1) /ₛ (⟨p.1,rfl⟩:Fiber (projection p.1)) : Circle):ℂ)^n)*p.2 = _
    rw [← inv_sdiv_eq_sdiv_rev,e.sdiv_principalSection hp]
    rfl

theorem continuous_classOf (n : ℤ) : Continuous (classOf (X := X) n) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let e := trivializationAt Circle (Fiber (X := X)) (projection p.1)
  have hp : projection p.1 ∈ e.baseSet := mem_baseSet_trivializationAt Circle (Fiber (X := X)) _
  have hproj : Continuous (fun t : Pair X n => projection t.1) := continuous_quot_mk.comp continuous_fst
  apply (OrbitAssociatedLine.trivialization n e).continuousAt_of_comp_left (f := classOf n) (x := p) hproj.continuousAt hp
  have het : ContinuousAt (fun t : Pair X n => e (totalHomeomorph.symm t.1)) p :=
    (e.continuousAt (e.mem_source.mpr hp)).comp
      (totalHomeomorph.continuous_symm.continuousAt.comp continuous_fst.continuousAt)
  have hcoord := ((continuous_subtype_val.continuousAt.comp het.snd.inv).zpow₀ n
    (Or.inl (Circle.coe_ne_zero _))).mul (continuous_snd.continuousAt (x := p))
  apply (hproj.continuousAt.prodMk hcoord).congr_of_eventuallyEq
  have hnear := hproj.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hp)
  filter_upwards [hnear] with t ht
  exact classOf_chart n e t ht

theorem continuous_quotientMap (n : ℤ) : Continuous (quotientMap (X := X) n) :=
  (continuous_classOf n).quotient_lift _

/-- The inverse in one genuine principal chart chooses its actual original
section and the associated complex coordinate. -/
theorem inverse_on_chart (n : ℤ) (e : Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
    [MemTrivializationAtlas e] (z : TotalSpace ℂ (Line (X := X) n)) :
    (quotientEquiv n).symm z=
      Quotient.mk _ (show Pair X n from ((e.principalSection z.proj).val,
        (OrbitAssociatedLine.trivialization n e z).2)) := by
  apply (quotientEquiv n).injective
  rw [Equiv.apply_symm_apply]
  change z=classOf n ((e.principalSection z.proj).val,z.snd (e.principalSection z.proj))
  rw [classOf_fiber]
  change (⟨z.proj,z.snd⟩:TotalSpace ℂ (Line n))=_
  apply congrArg (TotalSpace.mk z.proj)
  exact ((evaluation n z.proj (e.principalSection z.proj)).symm_apply_apply z.snd).symm

theorem continuous_inverse (n : ℤ) : Continuous (quotientEquiv (X := X) n).symm := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let e := trivializationAt Circle (Fiber (X := X)) z.proj
  have hz : z.proj ∈ e.baseSet := mem_baseSet_trivializationAt Circle (Fiber (X := X)) _
  have hsec : ContinuousAt (fun q => (e.principalSection q).val) z.proj :=
    totalHomeomorph.continuous.continuousAt.comp
      (e.continuousOn_principalSection.continuousAt (e.open_baseSet.mem_nhds hz))
  have hzproj : ContinuousAt (π ℂ (Line (X := X) n)) z :=
    (FiberBundle.continuous_proj (F := ℂ) (E := Line (X := X) n)).continuousAt
  have hcoord : ContinuousAt (fun t => (OrbitAssociatedLine.trivialization n e t).2) z :=
    ((OrbitAssociatedLine.trivialization n e).continuousAt
      ((OrbitAssociatedLine.trivialization n e).mem_source.mpr hz)).snd
  have hp : ContinuousAt (fun t => (show Pair X n from ((e.principalSection t.proj).val,
      (OrbitAssociatedLine.trivialization n e t).2))) z :=
    (hsec.comp hzproj).prodMk hcoord
  have h : ContinuousAt (fun t => (Quotient.mk _ (show Pair X n from
      ((e.principalSection t.proj).val,(OrbitAssociatedLine.trivialization n e t).2)) :
        AssociatedQuotient (X := X) n)) z := continuous_quot_mk.continuousAt.comp hp
  exact h.congr (Filter.Eventually.of_forall (fun t => (inverse_on_chart n e t).symm))

/-- The original diagonal associated quotient and the PC/GC line-bundle total
space have exactly the same topology, not merely equivalent point carriers. -/
def quotientHomeomorph (n : ℤ) : AssociatedQuotient (X := X) n ≃ₜ TotalSpace ℂ (Line (X := X) n) where
  toEquiv := quotientEquiv n
  continuous_toFun := continuous_quotientMap n
  continuous_invFun := continuous_inverse n

@[simp] theorem quotientHomeomorph_mk (n : ℤ) (p : Pair X n) :
    quotientHomeomorph n (Quotient.mk _ p)=classOf n p := rfl

end IndexTheory.Index.OrbitAssociatedQuotientTopology
#lint- only unusedArguments simpNF synTaut
