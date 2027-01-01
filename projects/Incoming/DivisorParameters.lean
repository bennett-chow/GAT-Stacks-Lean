/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted input comparison for the incoming resolution.
-/
import CotangentParameters
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalks

/-! # From closed-point equations to the actual divisor-parameter input -/

noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing
open DifferentialGeometry.PDE.RicciFlow

namespace MMPCheck.Projective

/-- Input at every closed scheme point. Only divisors through the point are indexed.
The equations generate their algebraic local ideals, including at intersections. -/
def crossing_equations {M : Scheme.{0}} {δ : Type*} (z : δ → M) (n : ℕ) : Prop :=
  ∀ x : M, IsClosed {x} →
    let R := M.presheaf.stalk x
    Module.finrank (ResidueField R) (CotangentSpace R) = n ∧
    ∃ a : {i // z i ⤳ x} → maximalIdeal R,
      LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent (a i)) ∧
      ∀ i, ∀ hi : z i ⤳ x, Ideal.comap (M.presheaf.stalkSpecializes hi).hom
        (maximalIdeal (M.presheaf.stalk (z i))) = Ideal.span {(a ⟨i, hi⟩ : R)}

/-- Exact consumer for the dimension n+2 branch of the linear contract. -/
theorem divisor_parameters_of_cotangent {M : Scheme.{0}}
    (s : M ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s]
    {δ : Type*} (z : δ → M) (n : ℕ) (h : crossing_equations z (n + 2)) :
    nativeDiscPointDivisorParameters s z (n + 2) := by
  classical
  have := LocallyOfFiniteType.isLocallyNoetherian s
  intro p
  let x := p.val (IsLocalRing.closedPoint ℂ)
  have hx : IsClosed {x} := ((pointEquivClosedPoint s) p).property
  obtain ⟨hn, a, ha, hi⟩ := h x hx
  obtain ⟨t, k, ht, hk, he⟩ := parameters_preserving_equations hn a ha
  let l : δ → Fin (n + 2) := fun i => if h' : z i ⤳ x then k ⟨i, h'⟩ else 0
  have hl (i : δ) (h' : z i ⤳ x) : l i = k ⟨i, h'⟩ := dite_eq_left h'
  refine ⟨t, l, ht, ?_, ?_⟩
  · intro i h₁ j h₂ hij
    rw [hl i h₁, hl j h₂] at hij
    exact congrArg Subtype.val (hk hij)
  · intro i h'
    rw [hl i h', he]
    exact hi i h'

end MMPCheck.Projective
end
