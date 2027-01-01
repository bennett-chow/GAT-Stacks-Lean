import IndexTheory.Index.OrbitLineEvaluation
import Mathlib.Topology.FiberBundle.Constructions

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OrbitLinePullbackHomeomorph
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine
variable {X Y : Type*} [MulAction Circle X] [MulAction Circle Y]
  [IsCancelSMul Circle X] [IsCancelSMul Circle Y]
  (j : Y → X) (hj : ∀ (z : Circle) y, j (z • y)=z • j y)

/-- The actual associated line over Y and the literal pullback over its orbit
map are equivalent by restriction on each original principal fiber. -/
def totalEquiv (n : ℤ) : TotalSpace ℂ (Line (X := Y) n) ≃
    TotalSpace ℂ ((OrbitLinePullback.baseMap j hj) *ᵖ (Line (X := X) n)) where
  toFun s := ⟨s.proj,(OrbitLinePullback.fiberEquiv j hj n s.proj).symm s.snd⟩
  invFun s := ⟨s.proj,OrbitLinePullback.fiberEquiv j hj n s.proj s.snd⟩
  left_inv s := by cases s; simp only [ContinuousLinearEquiv.apply_symm_apply]
  right_inv s := by
    rcases s with ⟨q,s⟩
    apply congrArg (TotalSpace.mk q)
    exact (OrbitLinePullback.fiberEquiv j hj n q).symm_apply_apply s

@[simp] theorem totalEquiv_proj (n : ℤ) (s : TotalSpace ℂ (Line (X := Y) n)) :
    (totalEquiv j hj n s).proj=s.proj := rfl

@[simp] theorem totalEquiv_lift (n : ℤ) (s : TotalSpace ℂ (Line (X := Y) n)) :
    Pullback.lift (OrbitLinePullback.baseMap j hj) (totalEquiv j hj n s)=
      OrbitLineTotalMap.totalMap j hj n s := rfl

variable [TopologicalSpace X] [TopologicalSpace Y]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
  [FiberBundle Circle (Fiber (X := Y))] [Bundle.IsPrincipalBundle (Fiber (X := Y))]

include hj in
theorem continuous_totalEquiv (hc : Continuous j) (n : ℤ) :
    Continuous (totalEquiv j hj n) := by
  apply (inducing_pullbackTotalSpaceEmbedding ℂ (Line (X := X) n)
    (OrbitLinePullback.baseMap j hj)).continuous_iff.mpr
  exact (FiberBundle.continuous_proj ℂ (Line (X := Y) n)).prodMk
    (OrbitLineTotalMap.continuous_totalMap j hj hc n)

include hj in
/-- The inverse is jointly continuous: in an actual Y principal chart its
fiber coordinate is evaluation of the original X vector at the actual image
of that chart's principal section. -/
theorem continuous_totalEquiv_symm (hc : Continuous j) (n : ℤ) :
    Continuous (totalEquiv j hj n).symm := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let f := OrbitLinePullback.baseMap j hj
  let P := TotalSpace ℂ (f *ᵖ (Line (X := X) n))
  let e := trivializationAt Circle (Fiber (X := Y)) p.proj
  have hp : p.proj ∈ e.baseSet := mem_baseSet_trivializationAt Circle (Fiber (X := Y)) _
  have hb : Continuous (fun s : P => s.proj) := Pullback.continuous_proj ℂ (Line (X := X) n) f
  have hy : ContinuousAt (fun s : P => (e.principalSection s.proj).val) p :=
    totalHomeomorph.continuous.continuousAt.comp
      ((e.continuousOn_principalSection.continuousAt (e.open_baseSet.mem_nhds hp)).comp hb.continuousAt)
  let ev : P → OrbitLineEvaluation.Domain (X := X) n := fun s =>
    ⟨(j (e.principalSection s.proj).val,Pullback.lift f s),by
      change projection (j (e.principalSection s.proj).val)=f s.proj
      rw [← OrbitLinePullback.baseMap_projection j hj,(e.principalSection s.proj).property]⟩
  have hev : ContinuousAt ev p :=
    ((hc.continuousAt.comp hy).prodMk
      (Pullback.continuous_lift ℂ (Line (X := X) n) f).continuousAt).codRestrict _
  have hcoord : ContinuousAt (fun s : P => OrbitLineEvaluation.value n (ev s)) p :=
    (OrbitLineEvaluation.continuous_value n).continuousAt.comp hev
  let l := OrbitAssociatedLine.trivialization n e
  refine l.continuousAt_of_comp_left (f := (totalEquiv j hj n).symm) hb.continuousAt hp ?_
  have heq : (fun s : P => l ((totalEquiv j hj n).symm s))=
      (fun s : P => (s.proj,OrbitLineEvaluation.value n (ev s))) := by
    funext s
    apply Prod.ext
    · rfl
    · exact OrbitLinePullback.fiberEquiv_apply j hj n s.proj s.snd (e.principalSection s.proj)
  change ContinuousAt (fun s : P => l ((totalEquiv j hj n).symm s)) p
  rw [heq]
  exact hb.continuousAt.prodMk hcoord

/-- A whole-total-space homeomorphism to the genuine pullback bundle. The
proof retains the original quotient bases, principal fibers, character and
both associated total-space topologies. -/
def homeomorph (hc : Continuous j) (n : ℤ) : TotalSpace ℂ (Line (X := Y) n) ≃ₜ
    TotalSpace ℂ ((OrbitLinePullback.baseMap j hj) *ᵖ (Line (X := X) n)) where
  toEquiv := totalEquiv j hj n
  continuous_toFun := continuous_totalEquiv j hj hc n
  continuous_invFun := continuous_totalEquiv_symm j hj hc n

@[simp] theorem homeomorph_proj (hc : Continuous j) (n : ℤ)
    (s : TotalSpace ℂ (Line (X := Y) n)) : (homeomorph j hj hc n s).proj=s.proj := rfl

/-- The inverse is literally restriction of the actual equivariant function. -/
theorem homeomorph_symm_apply (hc : Continuous j) (n : ℤ)
    (s : TotalSpace ℂ ((OrbitLinePullback.baseMap j hj) *ᵖ (Line (X := X) n)))
    (y : Fiber s.proj) :
    ((homeomorph j hj hc n).symm s).snd y=(show Line (X := X) n (OrbitLinePullback.baseMap j hj s.proj) from s.snd)
      (OrbitLinePullback.fiberMap j hj s.proj y) :=
  OrbitLinePullback.fiberEquiv_apply j hj n s.proj s.snd y

end IndexTheory.Index.OrbitLinePullbackHomeomorph
#lint- only unusedArguments simpNF synTaut
