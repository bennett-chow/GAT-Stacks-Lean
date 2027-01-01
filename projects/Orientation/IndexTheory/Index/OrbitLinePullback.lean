import IndexTheory.Index.OrbitAssociatedQuotientTopology

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OrbitLinePullback
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine
open IndexTheory.Donaldson.ComplexHopfAtlas (circleCharacter)
variable {X Y : Type*}
  [MulAction Circle X] [MulAction Circle Y]
  (j : Y → X) (hj : ∀ (z : Circle) y, j (z • y)=z • j y)

/-- The actual map of orbit quotients induced by the original equivariant map. -/
def baseMap : QuotientBase (X := Y) → QuotientBase (X := X) :=
  Quotient.lift (fun y => projection (j y)) (by
    rintro y v ⟨z,hz⟩
    apply Quotient.sound
    exact ⟨z,(hj z v).symm.trans (congrArg j hz)⟩)

@[simp] theorem baseMap_projection (y : Y) :
    baseMap j hj (projection y)=projection (j y) := rfl

include hj in
theorem continuous_baseMap [TopologicalSpace X] [TopologicalSpace Y] (hc : Continuous j) : Continuous (baseMap j hj) :=
  (continuous_quot_mk.comp hc).quotient_lift _

include hj in
/-- An equivariant inclusion induces an inclusion of the actual orbit quotients. -/
theorem baseMap_injective (hi : Function.Injective j) : Function.Injective (baseMap j hj) := by
  intro q r
  induction q using Quotient.inductionOn with | _ y =>
    induction r using Quotient.inductionOn with | _ v =>
      intro h
      obtain ⟨z,hz⟩ := Quotient.exact h
      apply Quotient.sound
      exact ⟨z,hi ((hj z v).trans hz)⟩

/-- The map on a literal orbit fiber, retaining the original point. -/
def fiberMap (q : QuotientBase (X := Y)) (y : Fiber q) : Fiber (baseMap j hj q) :=
  ⟨j y.val,by rw [← baseMap_projection j hj y.val,y.property]⟩

@[simp] theorem fiberMap_val (q : QuotientBase (X := Y)) (y : Fiber q) :
    (fiberMap j hj q y).val=j y.val := rfl

include hj in
theorem fiberMap_smul (q : QuotientBase (X := Y)) (z : Circle) (y : Fiber q) :
    fiberMap j hj q (z • y)=z • fiberMap j hj q y :=
  Subtype.ext (hj z y.val)

variable [IsCancelSMul Circle X] [IsCancelSMul Circle Y]

/-- Restrict an actual equivariant function along the genuine fiber map. This
is the canonical associated-line pullback, not an arbitrary one-dimensional
linear equivalence. -/
def restrict (n : ℤ) (q : QuotientBase (X := Y)) :
    Line (X := X) n (baseMap j hj q) →L[ℂ] Line (X := Y) n q where
  toFun s :=
    { toFun := fun y => s (fiberMap j hj q y)
      map_smul' := fun z y => by rw [fiberMap_smul,map_smulₛₗ] }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := MulActionHom.continuous_iff.mpr (fun y =>
    MulActionHom.continuous_eval (fiberMap j hj q y))

omit [IsCancelSMul Circle X] [IsCancelSMul Circle Y] in
@[simp] theorem restrict_apply (n : ℤ) (q : QuotientBase (X := Y))
    (s : Line (X := X) n (baseMap j hj q)) (y : Fiber q) :
    restrict j hj n q s y=s (fiberMap j hj q y) := rfl

/-- The pullback is bijective because both actual fibers are circle torsors.
The representative used in the proof is not part of the resulting map. -/
theorem restrict_bijective (n : ℤ) (q : QuotientBase (X := Y)) :
    Function.Bijective (restrict j hj n q) := by
  let y : Fiber q := ⟨q.out,Quotient.out_eq q⟩
  have he : (restrict j hj n q : _ → _)=
      (evaluation n q y).symm ∘ evaluation n (baseMap j hj q) (fiberMap j hj q y) := by
    funext s
    apply (evaluation n q y).injective
    change s (fiberMap j hj q y)=_
    simp only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply,evaluation_apply]
  rw [he]
  exact (evaluation n q y).symm.bijective.comp
    (evaluation n (baseMap j hj q) (fiberMap j hj q y)).bijective

/-- Canonical continuous complex-linear identification of the original line
fiber with the pullback fiber, proved by actual restriction of functions. -/
def fiberEquiv (n : ℤ) (q : QuotientBase (X := Y)) :
    Line (X := X) n (baseMap j hj q) ≃L[ℂ] Line (X := Y) n q := by
  let y : Fiber q := ⟨q.out,Quotient.out_eq q⟩
  exact (evaluation n (baseMap j hj q) (fiberMap j hj q y)).trans (evaluation n q y).symm

theorem fiberEquiv_eq_restrict (n : ℤ) (q : QuotientBase (X := Y)) :
    (fiberEquiv j hj n q : _ → _)=restrict j hj n q := by
  funext s
  apply (evaluation n q ⟨q.out,Quotient.out_eq q⟩).injective
  exact (evaluation n q ⟨q.out,Quotient.out_eq q⟩).apply_symm_apply _

@[simp] theorem fiberEquiv_apply (n : ℤ) (q : QuotientBase (X := Y))
    (s : Line (X := X) n (baseMap j hj q)) (y : Fiber q) :
    fiberEquiv j hj n q s y=s (fiberMap j hj q y) := by
  rw [fiberEquiv_eq_restrict]
  rfl

/-- The inverse keeps the complex coordinate at every original representative;
this is the exact representative identity required by line restriction. -/
theorem fiberEquiv_symm_apply (n : ℤ) (q : QuotientBase (X := Y))
    (s : Line (X := Y) n q) (y : Fiber q) :
    (fiberEquiv j hj n q).symm s (fiberMap j hj q y)=s y := by
  rw [← fiberEquiv_apply j hj n q]
  exact congrArg (fun t : Line (X := Y) n q => t y)
    ((fiberEquiv j hj n q).apply_symm_apply s)

end IndexTheory.Index.OrbitLinePullback
#lint- only unusedArguments simpNF synTaut
