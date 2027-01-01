import IndexTheory.Index.ReducibleCompactExcision
import IndexTheory.Index.UniversalCircle4
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.RecenterSolutionQuotient
open Set Topology
open ReducibleCompactExcision ReducibleEquationRecenter OriginalProductCircleAction
open CompactCircleSolutionQuotient ZeroSetCircleExcision

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The actual recentered zero set and the original perturbed SW fiber have
exactly their original subtype topologies under the genuine translation. -/
def solutionHomeomorph (G : P × E → F) (f1 : P × E → Z) (p : P) (u : E) (η : Z) :
    {x : P × E // equation G f1 p u η x=0} ≃ₜ {x : P × E // G x=0 ∧ f1 x=η} :=
  (recenterHomeomorph p u).subtype (fun x => by
    change (G (recenter p u x),f1 (recenter p u x)-η)=(0,0) ↔
      G (recenter p u x)=0 ∧ f1 (recenter p u x)=η
    rw [Prod.mk.injEq,sub_eq_zero])

/-- Genuine translation conjugates weight-one linear phase to physical phase
on the original spinor, with the connection coordinate unchanged. -/
theorem recenter_circle (p : P) (u : E) (z : Circle) (x : P × E) :
    recenter p u (fixedFirst P E z x)=UniversalCircle4.shiftCircle u z (recenter p u x) := by
  apply Prod.ext
  · rfl
  · change (z : ℂ) • x.2-u=(z : ℂ) • (u+(x.2-u))-u
    congr 1
    abel

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
private theorem shift_one (u : E) (x : P × E) : UniversalCircle4.shiftCircle u 1 x=x := by
  apply Prod.ext
  · rfl
  · simp [UniversalCircle4.shiftCircle]
omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
private theorem shift_mul (u : E) (z t : Circle) (x : P × E) :
    UniversalCircle4.shiftCircle u (z*t) x=
      UniversalCircle4.shiftCircle u z (UniversalCircle4.shiftCircle u t x) := by
  apply Prod.ext
  · rfl
  · simp only [UniversalCircle4.shiftCircle,Circle.coe_mul,mul_smul]
    congr 1
    congr 1
    abel

/-- Original physical Circle action on the full solution fiber, including the
reducible. This is the literal restriction used by the compact quotient. -/
abbrev originalSolutionAction (G : P × E → F) (f1 : P × E → Z) (u : E) (η : Z)
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔
      x ∈ {x | G x=0 ∧ f1 x=η}) : MulAction Circle {x : P × E // G x=0 ∧ f1 x=η} :=
  invariantSetAction _ (UniversalCircle4.shiftCircle u) (shift_one u) (shift_mul u) hs

/-- Recentered and original SW orbit quotients are homeomorphic for their actual
quotient topologies. No replacement moduli space or bijection-only surrogate is used. -/
def quotientHomeomorph (G : P × E → F) (f1 : P × E → Z) (p : P) (u : E) (η : Z)
    (heq : ∀ z x, equation G f1 p u η (fixedFirst P E z x)=
      fixedSecond F Z z (equation G f1 p u η x))
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔
      x ∈ {x | G x=0 ∧ f1 x=η}) :
    letI a0 := zeroAction (equation G f1 p u η) (fixedFirst P E) (fixedSecond F Z) heq
    letI a1 := originalSolutionAction G f1 u η hs
    UniversalCircleQuotient4.orbitQuotient a0 ≃ₜ UniversalCircleQuotient4.orbitQuotient a1 := by
  letI a0 := zeroAction (equation G f1 p u η) (fixedFirst P E) (fixedSecond F Z) heq
  letI a1 := originalSolutionAction G f1 u η hs
  let e := solutionHomeomorph G f1 p u η
  apply Homeomorph.Quotient.congr e
  intro x y
  change (∃ z : Circle, z • y=x) ↔ ∃ z : Circle, z • e y=e x
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    apply Subtype.ext
    change UniversalCircle4.shiftCircle u z (recenter p u y.val)=recenter p u x.val
    rw [← recenter_circle]
    exact congrArg (recenter p u) (congrArg Subtype.val hz)
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    apply Subtype.ext
    apply (recenterHomeomorph p u).injective
    change recenter p u (fixedFirst P E z y.val)=recenter p u x.val
    rw [recenter_circle]
    exact congrArg Subtype.val hz
/-- A genuine homeomorphism transports compactness and the ENTIRE frontier,
including its projective model. This is used for the actual recentering above. -/
theorem transport_compact_frontier {X Y W : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (e : X ≃ₜ Y) (S : Set X) (hc : IsCompact S)
    (hfront : Nonempty (frontier S ≃ₜ Projectivization ℂ W)) :
    IsCompact (e '' S) ∧ Nonempty (frontier (e '' S) ≃ₜ Projectivization ℂ W) := by
  obtain ⟨h⟩ := hfront
  exact ⟨hc.image e.continuous,
    ⟨((e.image (frontier S)).trans (Homeomorph.setCongr (e.image_frontier S))).symm.trans h⟩⟩
end IndexTheory.Index.RecenterSolutionQuotient
#lint- only unusedArguments simpNF synTaut
