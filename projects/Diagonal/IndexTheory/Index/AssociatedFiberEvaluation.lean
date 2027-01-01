import IndexTheory.Index.OrbitAssociatedQuotientTopology

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.AssociatedFiberEvaluation
open Set Topology Bundle
open OrbitPrincipalFiber OrbitAssociatedLine
variable {X : Type*} [TopologicalSpace X] [MulAction Circle X] [IsCancelSMul Circle X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]

/-- Evaluation at an actual original representative is multiplication by its
actual principal-chart circle coordinate, to the selected character weight. -/
theorem evaluation_chart (n : ℤ)
    (e : Bundle.Trivialization Circle (π Circle (Fiber (X := X)))) [MemTrivializationAtlas e]
    (p : TotalSpace ℂ (Line (X := X) n)) (x : Fiber p.proj) (hp : p.proj ∈ e.baseSet) :
    p.snd x=(((e (totalHomeomorph.symm x.val)).2:Circle):ℂ)^n*
      (OrbitAssociatedLine.trivialization n e p).2 := by
  have hx : x=(e ⟨p.proj,x⟩).2 • e.principalSection p.proj := by
    rw [← e.sdiv_principalSection hp,sdiv_smul]
  have ht : (⟨p.proj,x⟩:Total (X := X))=totalHomeomorph.symm x.val := by
    apply totalHomeomorph.injective
    exact (totalHomeomorph.apply_symm_apply x.val).symm
  calc
    p.snd x=p.snd ((e ⟨p.proj,x⟩).2 • e.principalSection p.proj) := congrArg p.snd hx
    _=(((e ⟨p.proj,x⟩).2:Circle):ℂ)^n*(OrbitAssociatedLine.trivialization n e p).2 :=
      map_smulₛₗ p.snd _ _
    _=_ := by rw [ht]

/-- Variable-fiber evaluation is continuous, derived from the actual bundle
charts. This is not a separately supplied continuity premise. -/
theorem continuousAt_evaluation {T : Type*} [TopologicalSpace T] (n : ℤ)
    (p : T → TotalSpace ℂ (Line (X := X) n)) (x : T → X)
    (hb : ∀ t, projection (x t)=(p t).proj) (t : T)
    (hp : ContinuousAt p t) (hx : ContinuousAt x t) :
    ContinuousAt (fun t => (p t).snd ⟨x t,hb t⟩) t := by
  let e := trivializationAt Circle (Fiber (X := X)) (p t).proj
  have ht : (p t).proj ∈ e.baseSet := mem_baseSet_trivializationAt Circle (Fiber (X := X)) _
  have hprincipal : ContinuousAt (fun u => e (totalHomeomorph.symm (x u))) t :=
    (e.continuousAt (e.mem_source.mpr (by change projection (x t) ∈ e.baseSet; rwa [hb]))).comp
      (totalHomeomorph.continuous_symm.continuousAt.comp hx)
  have hline : ContinuousAt (fun u => OrbitAssociatedLine.trivialization n e (p u)) t :=
    ((OrbitAssociatedLine.trivialization n e).continuousAt
      ((OrbitAssociatedLine.trivialization n e).mem_source.mpr ht)).comp hp
  have hc := ((continuous_subtype_val.continuousAt.comp hprincipal.snd).zpow₀ n
    (Or.inl (Circle.coe_ne_zero _))).mul hline.snd
  apply hc.congr_of_eventuallyEq
  have hnear := ((FiberBundle.continuous_proj ℂ (Line (X := X) n)).continuousAt.comp hp).preimage_mem_nhds
    (e.open_baseSet.mem_nhds ht)
  filter_upwards [hnear] with u hu
  exact evaluation_chart n e (p u) ⟨x u,hb u⟩ hu

theorem continuous_evaluation {T : Type*} [TopologicalSpace T] (n : ℤ)
    (p : T → TotalSpace ℂ (Line (X := X) n)) (x : T → X)
    (hb : ∀ t, projection (x t)=(p t).proj) (hp : Continuous p) (hx : Continuous x) :
    Continuous (fun t => (p t).snd ⟨x t,hb t⟩) :=
  continuous_iff_continuousAt.mpr (fun t => continuousAt_evaluation n p x hb t hp.continuousAt hx.continuousAt)

end IndexTheory.Index.AssociatedFiberEvaluation
#lint- only unusedArguments simpNF synTaut
