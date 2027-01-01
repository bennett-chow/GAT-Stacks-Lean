import IndexTheory.Index.OrbitLinePullback

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OrbitLineTotalMap
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine OrbitAssociatedQuotient
variable {X Y : Type*} [MulAction Circle X] [MulAction Circle Y]
  [IsCancelSMul Circle X] [IsCancelSMul Circle Y]
  (j : Y → X) (hj : ∀ (z : Circle) y, j (z • y)=z • j y)

/-- The total map uses the inverse of literal restriction on each actual orbit
fiber and the genuine orbit map on the base. -/
def totalMap (n : ℤ) : TotalSpace ℂ (Line (X := Y) n) → TotalSpace ℂ (Line (X := X) n) :=
  fun s => ⟨OrbitLinePullback.baseMap j hj s.proj,
    (OrbitLinePullback.fiberEquiv j hj n s.proj).symm s.snd⟩

@[simp] theorem totalMap_proj (n : ℤ) (s : TotalSpace ℂ (Line (X := Y) n)) :
    (totalMap j hj n s).proj=OrbitLinePullback.baseMap j hj s.proj := rfl

/-- Every original representative keeps precisely the same complex coordinate;
the weight is unchanged, including weight one. -/
theorem totalMap_classOf (n : ℤ) (p : Pair Y n) :
    totalMap j hj n (classOf n p)=classOf n (show Pair X n from (j p.1,p.2)) := by
  change (⟨OrbitLinePullback.baseMap j hj (projection p.1),
    (OrbitLinePullback.fiberEquiv j hj n (projection p.1)).symm
      ((evaluation n (projection p.1) ⟨p.1,rfl⟩).symm p.2)⟩ : TotalSpace ℂ (Line (X := X) n))=_
  change (⟨projection (j p.1),_⟩ : TotalSpace ℂ (Line (X := X) n))=
    ⟨projection (j p.1),(evaluation n _ ⟨j p.1,rfl⟩).symm p.2⟩
  apply congrArg (TotalSpace.mk (projection (j p.1)))
  apply (evaluation n (projection (j p.1)) ⟨j p.1,rfl⟩).injective
  change (OrbitLinePullback.fiberEquiv j hj n (projection p.1)).symm
      ((evaluation n (projection p.1) ⟨p.1,rfl⟩).symm p.2)
      (OrbitLinePullback.fiberMap j hj (projection p.1) ⟨p.1,rfl⟩)=_
  rw [OrbitLinePullback.fiberEquiv_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
  exact (evaluation n (projection p.1) ⟨p.1,rfl⟩).apply_symm_apply p.2

variable [TopologicalSpace X] [TopologicalSpace Y]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
  [FiberBundle Circle (Fiber (X := Y))] [Bundle.IsPrincipalBundle (Fiber (X := Y))]

include hj in
/-- The literal associated total map is continuous in the actual PC/GC bundle
topologies, proved through the original diagonal quotient topology. -/
theorem continuous_totalMap (hc : Continuous j) (n : ℤ) : Continuous (totalMap j hj n) := by
  have hp : Continuous (fun p : Pair Y n => classOf n (show Pair X n from (j p.1,p.2))) :=
    (OrbitAssociatedQuotientTopology.continuous_classOf n).comp
      ((hc.comp continuous_fst).prodMk continuous_snd)
  have hq : Continuous ((totalMap j hj n) ∘ (quotientMap (X := Y) n)) := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    change Continuous (fun p : Pair Y n => totalMap j hj n (classOf n p))
    simpa only [totalMap_classOf] using hp
  have hh := hq.comp (OrbitAssociatedQuotientTopology.quotientHomeomorph (X := Y) n).continuous_symm
  apply hh.congr
  intro s
  exact congrArg (totalMap j hj n) ((quotientEquiv (X := Y) n).apply_symm_apply s)

end IndexTheory.Index.OrbitLineTotalMap
#lint- only unusedArguments simpNF synTaut
