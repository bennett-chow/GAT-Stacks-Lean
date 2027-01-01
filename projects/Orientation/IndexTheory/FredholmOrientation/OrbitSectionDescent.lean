import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Linter

/-! Exact descent of an equivariant continuous section to the original orbit
quotients. No representative section, local compactness, or principal-bundle
assertion is used. Later orientation-cover applications retain these maps. -/

noncomputable section

namespace IndexTheory.FredholmOrientation.OrbitSectionDescent

variable {Γ B T : Type*} [Group Γ]
  [MulAction Γ B] [MulAction Γ T] [TopologicalSpace B] [TopologicalSpace T]

/-- The induced map on the literal orbit quotients. -/
def descend (s : B → T) (hs : ∀ (g : Γ) b, s (g • b) = g • s b) :
    Quotient (MulAction.orbitRel Γ B) → Quotient (MulAction.orbitRel Γ T) :=
  Quotient.map s (by
    intro x y h
    obtain ⟨g, hg⟩ := h
    exact ⟨g, (hs g y).symm.trans (congrArg s hg)⟩)

omit [TopologicalSpace B] [TopologicalSpace T] in
theorem descend_mk (s : B → T) (hs : ∀ (g : Γ) b, s (g • b) = g • s b) (b : B) :
    descend s hs (Quotient.mk _ b) = Quotient.mk _ (s b) := rfl

/-- Continuity follows from the quotient topology itself. -/
theorem continuous_descend (s : B → T)
    (hs : ∀ (g : Γ) b, s (g • b) = g • s b) (hsc : Continuous s) :
    Continuous (descend s hs) :=
  hsc.quotient_map' _

omit [TopologicalSpace B] [TopologicalSpace T] in
/-- A section of the actual projection descends as a section of its actual
orbit projection. Both maps are specified on every original representative. -/
theorem section_descend (s : B → T) (p : T → B)
    (hs : ∀ (g : Γ) b, s (g • b) = g • s b)
    (hp : ∀ (g : Γ) t, p (g • t) = g • p t)
    (hsection : ∀ b, p (s b) = b)
    (b : Quotient (MulAction.orbitRel Γ B)) :
    descend p hp (descend s hs b) = b := by
  induction b using Quotient.inductionOn with
  | h b => simp only [descend_mk, hsection]

end IndexTheory.FredholmOrientation.OrbitSectionDescent

#lint- only unusedArguments simpNF checkType synTaut
