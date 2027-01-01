import IndexTheory.Index.OrbitAssociatedLine

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OrbitAssociatedQuotient
open Set Topology Bundle
open OrbitPrincipalFiber OrbitAssociatedLine
open IndexTheory.Donaldson.ComplexHopfAtlas (circleCharacter)
variable {X : Type*} [MulAction Circle X] [IsCancelSMul Circle X]

/-- The literal original-space times complex-line carrier, with weight n
recorded in its diagonal action. No quotient points are postulated. -/
def Pair (X : Type*) (_n : ℤ) := X × ℂ

instance pairAction (n : ℤ) : MulAction Circle (Pair X n) where
  smul z p := (z • p.1,(z:ℂ)^n*p.2)
  one_smul p := by
    change ((1:Circle) • p.1,((1:Circle):ℂ)^n*p.2)=p
    apply Prod.ext
    · exact one_smul Circle p.1
    · simp
  mul_smul z w p := by
    change ((z*w) • p.1,((z*w:Circle):ℂ)^n*p.2)=(z • (w • p.1),(z:ℂ)^n*((w:ℂ)^n*p.2))
    apply Prod.ext
    · exact mul_smul z w p.1
    · simp [mul_zpow,mul_assoc]

/-- The actual diagonal orbit quotient, in the convention
(z•x,z^n a) ~ (x,a). For n=1 this is the dual-Hopf convention. -/
abbrev AssociatedQuotient (n : ℤ) := Quotient (MulAction.orbitRel Circle (Pair X n))

def classOf (n : ℤ) (p : Pair X n) : TotalSpace ℂ (Line (X := X) n) :=
  ⟨projection p.1,(evaluation n _ ⟨p.1,rfl⟩).symm p.2⟩

theorem classOf_fiber (n : ℤ) (q : QuotientBase (X := X)) (x : Fiber q) (a : ℂ) :
    classOf n (x.val,a)=⟨q,(evaluation n q x).symm a⟩ := by
  rcases x with ⟨x,hx⟩
  subst q
  rfl

theorem classOf_smul (n : ℤ) (z : Circle) (p : Pair X n) :
    classOf n (z • p)=classOf n p := by
  let x : Fiber (projection p.1) := ⟨p.1,rfl⟩
  change classOf n ((z • x).val,(z:ℂ)^n*p.2)=classOf n (x.val,p.2)
  rw [classOf_fiber,classOf_fiber]
  congr 1
  exact MulActionHom.evalEquiv_symm_smul (circleCharacter n).toRepresentation x z p.2

/-- Equality of associated points is exactly the genuine diagonal orbit relation. -/
theorem classOf_eq_iff (n : ℤ) (p t : Pair X n) :
    classOf n p=classOf n t ↔ ∃ z : Circle, z • p=t := by
  constructor
  · intro h
    have hb : projection t.1=projection p.1 := (congrArg TotalSpace.proj h).symm
    let x : Fiber (projection p.1) := ⟨p.1,rfl⟩
    let y : Fiber (projection p.1) := ⟨t.1,hb⟩
    have hv : (evaluation n _ x).symm p.2=(evaluation n _ y).symm t.2 := by
      apply TotalSpace.mk_injective (F := ℂ) (projection p.1)
      rw [← classOf_fiber,← classOf_fiber]
      exact h
    obtain ⟨z,hz,ha⟩ := (MulActionHom.evalEquiv_symm_eq_iff_exists_smul
      (circleCharacter n).toRepresentation x y p.2 t.2).mp hv
    exact ⟨z,Prod.ext (congrArg Subtype.val hz).symm ha.symm⟩
  · rintro ⟨z,rfl⟩
    exact (classOf_smul n z p).symm

def quotientMap (n : ℤ) : AssociatedQuotient (X := X) n → TotalSpace ℂ (Line (X := X) n) :=
  Quotient.lift (classOf n) (by rintro p t ⟨z,hz⟩; exact ((classOf_eq_iff n t p).mpr ⟨z,hz⟩).symm)

@[simp] theorem quotientMap_mk (n : ℤ) (p : Pair X n) :
    quotientMap n (Quotient.mk _ p)=classOf n p := rfl

theorem quotientMap_bijective (n : ℤ) : Function.Bijective (quotientMap (X := X) n) := by
  constructor
  · intro p t
    induction p using Quotient.inductionOn with | _ p =>
      induction t using Quotient.inductionOn with | _ t =>
        intro h
        exact Quotient.sound ((classOf_eq_iff n t p).mp h.symm)
  · rintro ⟨q,f⟩
    let x : Fiber q := ⟨q.out,Quotient.out_eq q⟩
    refine ⟨Quotient.mk _ (show Pair X n from (x.val,f x)),?_⟩
    change classOf n (x.val,f x)=_
    rw [classOf_fiber]
    congr 1
    exact (evaluation n q x).symm_apply_apply f

/-- An exact equivalence between the actual associated quotient and the PC/GC
associated-line total carrier. Topological compatibility is proved separately. -/
def quotientEquiv (n : ℤ) : AssociatedQuotient (X := X) n ≃ TotalSpace ℂ (Line (X := X) n) :=
  Equiv.ofBijective (quotientMap n) (quotientMap_bijective n)

end IndexTheory.Index.OrbitAssociatedQuotient
#lint- only unusedArguments simpNF synTaut
