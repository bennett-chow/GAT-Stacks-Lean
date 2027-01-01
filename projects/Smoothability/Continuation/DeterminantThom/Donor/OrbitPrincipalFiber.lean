import Continuation.DeterminantThom.Donor.CircleCharacter
import Continuation.DeterminantThom.Bundle.Principal.Topology

/-! # Original orbit fibers and their principal-bundle structure -/

noncomputable section
namespace IndexTheory.Index.OrbitPrincipalFiber
open Set Topology Bundle
variable {X : Type*} [TopologicalSpace X] [MulAction Circle X]

/-- The actual orbit projection and its literal fibers. -/
abbrev QuotientBase := Quotient (MulAction.orbitRel Circle X)
abbrev projection : X → QuotientBase (X := X) := Quotient.mk _
abbrev Fiber (q : QuotientBase (X := X)) := {x : X // projection x = q}

omit [TopologicalSpace X] in
theorem projection_smul (z : Circle) (x : X) : projection (z • x) = projection x :=
  Quotient.sound ⟨z, rfl⟩

instance fiberNonempty (q : QuotientBase (X := X)) : Nonempty (Fiber q) :=
  ⟨⟨q.out, Quotient.out_eq q⟩⟩

instance fiberMulAction (q : QuotientBase (X := X)) : MulAction Circle (Fiber q) where
  smul z x := ⟨z • x.val, (projection_smul z x.val).trans x.property⟩
  one_smul x := Subtype.ext (one_smul Circle x.val)
  mul_smul z w x := Subtype.ext (mul_smul z w x.val)

omit [TopologicalSpace X] in
@[simp] theorem fiber_smul_coe (q : QuotientBase (X := X)) (z : Circle) (x : Fiber q) :
    (z • x : Fiber q).val = z • x.val := rfl

instance fiberContinuousSMul [ContinuousSMul Circle X] (q : QuotientBase (X := X)) :
    ContinuousSMul Circle (Fiber q) where
  continuous_smul := (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _

omit [TopologicalSpace X] in
theorem exists_fiber_smul_eq {q : QuotientBase (X := X)} (x y : Fiber q) :
    ∃ z : Circle, z • y = x := by
  obtain ⟨z, hz⟩ := Quotient.exact (x.property.trans y.property.symm)
  exact ⟨z, Subtype.ext hz⟩

instance fiberTorsor [IsCancelSMul Circle X] (q : QuotientBase (X := X)) :
    Torsor Circle (Fiber q) where
  __ := fiberMulAction q
  sdiv x y := Classical.choose (exists_fiber_smul_eq x y)
  sdiv_smul' x y := Classical.choose_spec (exists_fiber_smul_eq x y)
  smul_sdiv' z x := IsCancelSMul.right_cancel _ _ x.val
    (congrArg Subtype.val (Classical.choose_spec (exists_fiber_smul_eq (z • x) x)))

abbrev Total := TotalSpace Circle (Fiber (X := X))

/-- The fiber total space is exactly the original space, with no replacement
of its points or its topology by a separately assumed principal bundle. -/
def totalEquiv : Total (X := X) ≃ X where
  toFun x := x.snd.val
  invFun x := ⟨projection x, ⟨x, rfl⟩⟩
  left_inv := by rintro ⟨q, x, hx⟩; cases hx; rfl
  right_inv _ := rfl

instance totalTopology : TopologicalSpace (Total (X := X)) :=
  TopologicalSpace.induced totalEquiv inferInstance

def totalHomeomorph : Total (X := X) ≃ₜ X :=
  totalEquiv.toHomeomorphOfIsInducing (IsInducing.induced totalEquiv)

@[simp] theorem totalHomeomorph_apply (x : Total (X := X)) : totalHomeomorph x = x.snd.val := rfl

theorem totalHomeomorph_proj (x : Total (X := X)) : projection (totalHomeomorph x) = x.proj :=
  x.snd.property

/-- A genuine trivialization of the original orbit projection transports to
the literal fibers while preserving the actual projection equation. -/
def bundleTrivialization (e : Bundle.Trivialization Circle (projection (X := X))) :
    Bundle.Trivialization Circle (TotalSpace.proj (F := Circle) (E := Fiber (X := X))) :=
  let t := e.compHomeomorph totalHomeomorph
  { t with
    source_eq := by
      rw [t.source_eq]
      ext x
      simp only [mem_preimage, Function.comp_apply, totalHomeomorph_proj]
    proj_toFun := by intro x hx; exact (t.proj_toFun x hx).trans (totalHomeomorph_proj x) }

@[simp] theorem bundleTrivialization_baseSet
    (e : Bundle.Trivialization Circle (projection (X := X))) :
    (bundleTrivialization e).baseSet = e.baseSet := rfl

/-- An actual covering family of original orbit trivializations constructs
FiberBundle on the original-space total topology. -/
@[instance_reducible] def fiberBundle {ι : Type*}
    (e : ι → Bundle.Trivialization Circle (projection (X := X)))
    (hcover : ∀ q : QuotientBase (X := X), ∃ i, q ∈ (e i).baseSet) :
    FiberBundle Circle (Fiber (X := X)) where
  totalSpaceMk_isInducing' q := by
    have hc : IsInducing ((totalEquiv (X := X)) ∘
        (TotalSpace.mk q : Fiber (X := X) q → Total (X := X))) := by
      exact IsInducing.subtypeVal (t := {x : X | projection x = q})
    exact (IsInducing.induced (totalEquiv (X := X))).of_comp_iff.mp hc
  trivializationAtlas' := range (fun i => bundleTrivialization (e i))
  trivializationAt' q := bundleTrivialization (e (Classical.choose (hcover q)))
  mem_baseSet_trivializationAt' q := Classical.choose_spec (hcover q)
  trivialization_mem_atlas' q := ⟨Classical.choose (hcover q), rfl⟩

/-- Equivariance of those actual local trivializations makes the produced
bundle principal; freeness is used only for the genuine fiber torsors. -/
theorem principalBundle [IsCancelSMul Circle X] {ι : Type*}
    (e : ι → Bundle.Trivialization Circle (projection (X := X)))
    (hcover : ∀ q : QuotientBase (X := X), ∃ i, q ∈ (e i).baseSet)
    (heq : ∀ i (z : Circle) x, x ∈ (e i).source → (e i (z • x)).2 = z*(e i x).2) :
    let := fiberBundle e hcover
    Bundle.IsPrincipalBundle (Fiber (X := X)) := by
  let := fiberBundle e hcover
  refine ⟨?_⟩
  intro t ht q hq z x
  have ht' := ht.out
  change ∃ i, bundleTrivialization (e i) = t at ht'
  obtain ⟨i, rfl⟩ := ht'
  exact heq i z x.val (by
    simpa only [Trivialization.mem_source, x.property, bundleTrivialization_baseSet] using hq)

end IndexTheory.Index.OrbitPrincipalFiber
