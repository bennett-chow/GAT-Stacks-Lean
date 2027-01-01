import IndexTheory.Index.OrbitLineTotalMap

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OrbitLineEvaluation
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine
variable {X : Type*} [MulAction Circle X] [IsCancelSMul Circle X]

/-- A literal principal point and associated vector lying over the same orbit. -/
def Domain (n : ℤ) := {p : X × TotalSpace ℂ (Line (X := X) n) // projection p.1=p.2.proj}

def value (n : ℤ) (p : Domain (X := X) n) : ℂ :=
  p.val.2.snd ⟨p.val.1,p.property⟩

variable [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]

/-- The actual joint evaluation domain has its original fiber-product topology. -/
instance domainTopology (n : ℤ) : TopologicalSpace (Domain (X := X) n) :=
  inferInstanceAs (TopologicalSpace {p : X × TotalSpace ℂ (Line (X := X) n) // projection p.1=p.2.proj})

/-- Evaluation in a principal chart is the genuine character times the genuine
associated-line coordinate, including all positive and negative weights. -/
theorem value_in_chart (n : ℤ)
    (e : Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
    [MemTrivializationAtlas e] (p : Domain (X := X) n)
    (hp : projection p.val.1 ∈ e.baseSet) :
    value n p=(((e (totalHomeomorph.symm p.val.1)).2:Circle):ℂ)^n*
      (OrbitAssociatedLine.trivialization n e p.val.2).2 := by
  rcases p with ⟨⟨x,⟨q,s⟩⟩,hx⟩
  dsimp only at hx
  subst q
  let y : Fiber (projection x) := ⟨x,rfl⟩
  have hy : y=(y /ₛ e.principalSection (projection x) : Circle) • e.principalSection (projection x) :=
    (sdiv_smul y (e.principalSection (projection x))).symm
  change s y=(((e (totalHomeomorph.symm x)).2:Circle):ℂ)^n*
    s (e.principalSection (projection x))
  conv_lhs => rw [hy,map_smulₛₗ]
  rw [e.sdiv_principalSection hp]
  rfl

/-- Evaluation is jointly continuous on the actual principal/associated fiber
product; continuity of the point in its original topology is retained. -/
theorem continuous_value (n : ℤ) : Continuous (value (X := X) n) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let e := trivializationAt Circle (Fiber (X := X)) (projection p.val.1)
  have hp : projection p.val.1 ∈ e.baseSet := mem_baseSet_trivializationAt Circle (Fiber (X := X)) _
  have hx : Continuous (fun t : Domain (X := X) n => t.val.1) := continuous_subtype_val.fst
  have hs : Continuous (fun t : Domain (X := X) n => t.val.2) := continuous_subtype_val.snd
  have hproj : Continuous (fun t : Domain (X := X) n => projection t.val.1) :=
    continuous_quot_mk.comp hx
  have hphase : ContinuousAt (fun t : Domain (X := X) n =>
      e (totalHomeomorph.symm t.val.1)) p :=
    (e.continuousAt (e.mem_source.mpr hp)).comp
      (totalHomeomorph.continuous_symm.continuousAt.comp hx.continuousAt)
  have hline : ContinuousAt (fun t : Domain (X := X) n =>
      OrbitAssociatedLine.trivialization n e t.val.2) p :=
    ((OrbitAssociatedLine.trivialization n e).continuousAt
      ((OrbitAssociatedLine.trivialization n e).mem_source.mpr (p.property ▸ hp))).comp hs.continuousAt
  have hc := ((continuous_subtype_val.continuousAt.comp hphase.snd).zpow₀ n
    (Or.inl (Circle.coe_ne_zero _))).mul hline.snd
  apply hc.congr_of_eventuallyEq
  have hnear := hproj.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hp)
  filter_upwards [hnear] with t ht
  exact value_in_chart n e t ht

end IndexTheory.Index.OrbitLineEvaluation
#lint- only unusedArguments simpNF synTaut
