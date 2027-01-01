import IndexTheory.Index.EquivariantProductQuotient
import IndexTheory.Index.UniversalCircle4
import IndexTheory.Index.CirclePhaseSlice
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.PhysicalPhaseTrivialization
open Set Topology
open CirclePhaseSlice
variable {P E : Type*} [NormedAddCommGroup P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Literal functional-nonzero patch inside the supplied original invariant set. -/
abbrev Patch (S : Set (P × E)) (u : E) (ℓ : E →L[ℂ] ℂ) :=
  {x : S // ℓ (u+x.val.2)≠0}
/-- Positive-real representatives in the same original subset. -/
abbrev PositiveSlice (S : Set (P × E)) (u : E) (ℓ : E →L[ℂ] ℂ) :=
  {x : S // u+x.val.2 ∈ sliceSet ℓ}
omit [NormedSpace ℂ E] in
private theorem physical_sub (u v : E) : u+(v-u)=v := by abel

private def physicalChart (S : Set (P × E)) (u : E) (ℓ : E →L[ℂ] ℂ) :
    Patch S u ℓ ≃ₜ {x : P × Chart ℓ // (x.1,(x.2 : E)-u) ∈ S} where
  toFun x := ⟨(x.val.val.1,⟨u+x.val.val.2,x.property⟩),by
    change (x.val.val.1,(u+x.val.val.2)-u) ∈ S
    simpa only [add_sub_cancel_left] using x.val.property⟩
  invFun x := ⟨⟨(x.val.1,(x.val.2 : E)-u),x.property⟩,by
    change ℓ (u+((x.val.2 : E)-u))≠0
    rw [physical_sub]
    exact x.val.2.property⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · rfl
    · dsimp; abel
  right_inv x := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · apply Subtype.ext; exact physical_sub u _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def physicalSlice (S : Set (P × E)) (u : E) (ℓ : E →L[ℂ] ℂ) :
    {x : P × (Circle × Slice ℓ) // (x.1,(x.2.2 : E)-u) ∈ S} ≃ₜ
      Circle × PositiveSlice S u ℓ where
  toFun x := (x.val.2.1,⟨⟨(x.val.1,(x.val.2.2 : E)-u),x.property⟩,by
    change u+((x.val.2.2 : E)-u) ∈ sliceSet ℓ
    rw [physical_sub]
    exact x.val.2.2.property⟩)
  invFun x := ⟨(x.2.val.val.1,(x.1,⟨u+x.2.val.val.2,x.2.property⟩)),by
    change (x.2.val.val.1,(u+x.2.val.val.2)-u) ∈ S
    simpa only [add_sub_cancel_left] using x.2.val.property⟩
  left_inv x := by
    apply Subtype.ext; apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · apply Subtype.ext; exact physical_sub u _
  right_inv x := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · rfl
      · dsimp; abel
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Every genuinely invariant original subset has the actual local Circle-product
trivialization. This applies to fixed SW fibers and retained excision subsets;
no smooth quotient or manifold structure is assumed. -/
def phaseHomeomorph (S : Set (P × E)) (u : E) (ℓ : E →L[ℂ] ℂ)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S) :
    Patch S u ℓ ≃ₜ Circle × PositiveSlice S u ℓ :=
  (physicalChart S u ℓ).trans
    ((invariantConnectionPhaseHomeomorph ℓ {x : P × E | (x.1,x.2-u) ∈ S}
      (fun p z v => by
        have h := hS z (p,v-u)
        change (p,(z : ℂ) • (u+(v-u))-u) ∈ S ↔ (p,v-u) ∈ S at h
        rw [physical_sub] at h
        exact h)).trans (physicalSlice S u ℓ))

/-- Exact phase and normalized physical representatives of this trivialization. -/
theorem phaseHomeomorph_apply (S : Set (P × E)) (u : E) (ℓ : E →L[ℂ] ℂ)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
    (x : Patch S u ℓ) :
    (phaseHomeomorph S u ℓ hS x).1=phase ⟨ℓ (u+x.val.val.2),x.property⟩ ∧
    (phaseHomeomorph S u ℓ hS x).2.val.val=
      (x.val.val.1,normalizeScalar ℓ (u+x.val.val.2)-u) := ⟨rfl,rfl⟩

/-- The inverse restores the original physical weight-one Circle action. -/
theorem phaseHomeomorph_symm (S : Set (P × E)) (u : E) (ℓ : E →L[ℂ] ℂ)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
    (z : Circle) (y : PositiveSlice S u ℓ) :
    (phaseHomeomorph S u ℓ hS |>.symm (z,y)).val.val=
      UniversalCircle4.shiftCircle u z y.val.val := rfl
/-- The genuine product coordinates intertwine the supplied physical action
with left multiplication on Circle and the identity on the positive slice. -/
theorem phaseHomeomorph_equivariant (S : Set (P × E)) (u : E) (ℓ : E →L[ℂ] ℂ)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
    (a : MulAction Circle (Patch S u ℓ))
    (ha : ∀ (z : Circle) (x : Patch S u ℓ),
      (@SMul.smul Circle _ a.toSMul z x).val.val=UniversalCircle4.shiftCircle u z x.val.val) :
    let := a
    ∀ (z : Circle) x, phaseHomeomorph S u ℓ hS (z • x)=
      (z*(phaseHomeomorph S u ℓ hS x).1,(phaseHomeomorph S u ℓ hS x).2) := by
  let := a
  dsimp only
  intro z x
  have hax : (z • x).val.val=UniversalCircle4.shiftCircle u z x.val.val := ha z x
  apply Prod.ext
  · apply Circle.ext
    change phaseScalar (ℓ (u+(z • x).val.val.2))=
      (z : ℂ)*phaseScalar (ℓ (u+x.val.val.2))
    rw [hax]
    change phaseScalar (ℓ (u+((z : ℂ) • (u+x.val.val.2)-u)))=_
    rw [physical_sub,map_smul,smul_eq_mul,phaseScalar_mul_circle]
  · apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · change (z • x).val.val.1=x.val.val.1
      rw [hax]
      rfl
    · change normalizeScalar ℓ (u+(z • x).val.val.2)-u=
        normalizeScalar ℓ (u+x.val.val.2)-u
      rw [hax]
      change normalizeScalar ℓ (u+((z : ℂ) • (u+x.val.val.2)-u))-u=_
      rw [physical_sub]
      exact congrArg (fun v => v-u) (normalizeScalar_circle ℓ z (u+x.val.val.2))
end IndexTheory.Index.PhysicalPhaseTrivialization
#lint- only unusedArguments simpNF synTaut
