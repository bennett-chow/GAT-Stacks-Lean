import IndexTheory.Index.OrbitAssociatedQuotientTopology

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.AssociatedEquivariantMap
open Set Topology Bundle
open OrbitPrincipalFiber OrbitAssociatedLine OrbitAssociatedQuotient
variable {X Y : Type*} [MulAction Circle X] [MulAction Circle Y]
  (h : X → Y) (heq : ∀ (z : Circle) x, h (z • x)=z • h x)

/-- The map on the literal original orbit quotients. -/
def baseMap : QuotientBase (X := X) → QuotientBase (X := Y) :=
  Quotient.lift (fun x => projection (h x)) (by
    rintro x y ⟨z,hz⟩
    apply Quotient.sound
    exact ⟨z,(heq z y).symm.trans (congrArg h hz)⟩)

@[simp] theorem baseMap_mk (x : X) : baseMap h heq (projection x)=projection (h x) := rfl

/-- The induced map of literal original orbit fibers. -/
def fiberMap (q : QuotientBase (X := X)) (x : Fiber q) : Fiber (baseMap h heq q) :=
  ⟨h x.val,by rw [← baseMap_mk h heq,x.property]⟩

theorem fiberMap_equivariant (q : QuotientBase (X := X)) (z : Circle) (x : Fiber q) :
    fiberMap h heq q (z • x)=z • fiberMap h heq q x := Subtype.ext (heq z x.val)

variable [IsCancelSMul Circle X] [IsCancelSMul Circle Y]

/-- Equivariance alone makes this map bijective ON EACH orbit fiber. Global
injectivity or surjectivity of h is not assumed or needed. -/
theorem fiberMap_bijective (q : QuotientBase (X := X)) : Function.Bijective (fiberMap h heq q) := by
  constructor
  · intro x y hxy
    have hs := fiberMap_equivariant h heq q (x /ₛ y) y
    rw [sdiv_smul,hxy] at hs
    have hz : x /ₛ y=(1:Circle) := by
      apply IsCancelSMul.right_cancel (x /ₛ y) 1 (fiberMap h heq q y).val
      rw [one_smul]
      exact (congrArg Subtype.val hs).symm
    rw [← sdiv_smul x y,hz,one_smul]
  · intro y
    let x : Fiber q := ⟨q.out,Quotient.out_eq q⟩
    refine ⟨(y /ₛ fiberMap h heq q x) • x,?_⟩
    rw [fiberMap_equivariant,sdiv_smul]

def fiberEquiv (q : QuotientBase (X := X)) : Fiber q ≃ Fiber (baseMap h heq q) :=
  Equiv.ofBijective (fiberMap h heq q) (fiberMap_bijective h heq q)

/-- The pullback line isomorphism is complex-linear, using actual orbit-fiber
maps. It is defined through evaluation, then identified with precomposition. -/
def linePullback (n : ℤ) (q : QuotientBase (X := X)) :
    Line n (baseMap h heq q) ≃L[ℂ] Line n q :=
  (evaluation n _ (fiberMap h heq q ⟨q.out,Quotient.out_eq q⟩)).trans
    (evaluation n q ⟨q.out,Quotient.out_eq q⟩).symm

/-- The construction is the expected equivariant-function pullback at EVERY
actual original representative, not just at a chosen basepoint. -/
theorem linePullback_apply (n : ℤ) (q : QuotientBase (X := X))
    (f : Line n (baseMap h heq q)) (x : Fiber q) :
    linePullback h heq n q f x=f (fiberMap h heq q x) := by
  let x0 : Fiber q := ⟨q.out,Quotient.out_eq q⟩
  have hx : x=(x /ₛ x0) • x0 := (sdiv_smul x x0).symm
  rw [hx,fiberMap_equivariant,map_smulₛₗ,map_smulₛₗ]
  congr 1
  exact (evaluation n q x0).apply_symm_apply (f (fiberMap h heq q x0))

/-- Map of diagonal associated quotients, preserving the character and the
actual original representatives. -/
def associatedMap (n : ℤ) : AssociatedQuotient (X := X) n → AssociatedQuotient (X := Y) n :=
  Quotient.lift (fun p => Quotient.mk _ (show Pair Y n from (h p.1,p.2))) (by
    rintro p t ⟨z,hz⟩
    apply Quotient.sound
    refine ⟨z,?_⟩
    have hx := congrArg (fun p : Pair X n => p.1) hz
    have ha := congrArg (fun p : Pair X n => p.2) hz
    exact Prod.ext ((heq z t.1).symm.trans (congrArg h hx)) ha)

omit [IsCancelSMul Circle X] [IsCancelSMul Circle Y] in
@[simp] theorem associatedMap_mk (n : ℤ) (p : Pair X n) :
    associatedMap h heq n (Quotient.mk _ p)=Quotient.mk _ (show Pair Y n from (h p.1,p.2)) := rfl

variable [TopologicalSpace X] [TopologicalSpace Y]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
  [FiberBundle Circle (Fiber (X := Y))] [Bundle.IsPrincipalBundle (Fiber (X := Y))]

omit [IsCancelSMul Circle X] [IsCancelSMul Circle Y]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
  [FiberBundle Circle (Fiber (X := Y))] [Bundle.IsPrincipalBundle (Fiber (X := Y))] in
/-- A continuous equivariant original map induces a continuous associated quotient map. -/
theorem continuous_associatedMap (hc : Continuous h) (n : ℤ) : Continuous (associatedMap h heq n) := by
  apply Continuous.quotient_lift
  exact continuous_quot_mk.comp ((hc.comp continuous_fst).prodMk continuous_snd)

def totalMap (n : ℤ) : TotalSpace ℂ (Line (X := X) n) → TotalSpace ℂ (Line (X := Y) n) :=
  OrbitAssociatedQuotientTopology.quotientHomeomorph n ∘ associatedMap h heq n ∘
    (OrbitAssociatedQuotientTopology.quotientHomeomorph n).symm

theorem continuous_totalMap (hc : Continuous h) (n : ℤ) : Continuous (totalMap h heq n) :=
  (OrbitAssociatedQuotientTopology.quotientHomeomorph n).continuous.comp
    ((continuous_associatedMap h heq hc n).comp
      (OrbitAssociatedQuotientTopology.quotientHomeomorph n).continuous_symm)

theorem totalMap_classOf (n : ℤ) (p : Pair X n) :
    totalMap h heq n (classOf n p)=classOf n (h p.1,p.2) := by
  change OrbitAssociatedQuotientTopology.quotientHomeomorph n
    (associatedMap h heq n ((OrbitAssociatedQuotientTopology.quotientHomeomorph n).symm
      (OrbitAssociatedQuotientTopology.quotientHomeomorph n (Quotient.mk _ p))))=_
  rw [Homeomorph.symm_apply_apply,associatedMap_mk,OrbitAssociatedQuotientTopology.quotientHomeomorph_mk]

/-- The continuous total-space map is exactly inverse pullback on each fiber. -/
theorem totalMap_fiber (n : ℤ) (q : QuotientBase (X := X)) (f : Line n q) :
    totalMap h heq n ⟨q,f⟩=⟨baseMap h heq q,(linePullback h heq n q).symm f⟩ := by
  let x : Fiber q := ⟨q.out,Quotient.out_eq q⟩
  have hf : (⟨q,f⟩:TotalSpace ℂ (Line n))=classOf n (x.val,f x) := by
    rw [classOf_fiber]
    congr 1
    exact ((evaluation n q x).symm_apply_apply f).symm
  calc
    totalMap h heq n ⟨q,f⟩=totalMap h heq n (classOf n (x.val,f x)) := congrArg (totalMap h heq n) hf
    _=classOf n (h x.val,f x) := totalMap_classOf h heq n (show Pair X n from (x.val,f x))
    _=⟨baseMap h heq q,(linePullback h heq n q).symm f⟩ := ?_
  change classOf n ((fiberMap h heq q x).val,f x)=_
  rw [classOf_fiber]
  congr 1

end IndexTheory.Index.AssociatedEquivariantMap
#lint- only unusedArguments simpNF synTaut
