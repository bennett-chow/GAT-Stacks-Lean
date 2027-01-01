/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLeadingRoot
import OriginalDensityPowerSources

/-! # The algebraic alternatives for a complex polynomial fiber -/
noncomputable section
namespace DifferentialGeometry.PDE.RicciFlow
open Polynomial

/-- The larger ideal is used for small leading coefficient. On the other
branch, any single root over a repaired base point is a common zero. -/
def nativePolynomialBranchContract : Prop :=
  ∀ {m : ℕ} (I : Ideal (Polynomial (MvPolynomial (Fin m) ℂ))),
    let J := Ideal.comap C I
    (∀ (x : Fin m → ℂ), (∀ b ∈ J, MvPolynomial.eval x b = 0) →
      ∀ z : ℂ, ∀ Q ∈ I, (Q.map (MvPolynomial.eval x)).eval z = 0) ∨
    ∃ P ∈ I, 0 < P.natDegree ∧ I < I ⊔ Ideal.span {C P.leadingCoeff} ∧
      ∀ (x : Fin m → ℂ) (z : ℂ), (∀ b ∈ J, MvPolynomial.eval x b = 0) →
        MvPolynomial.eval x P.leadingCoeff ≠ 0 → (P.map (MvPolynomial.eval x)).eval z = 0 →
        ∀ Q ∈ I, (Q.map (MvPolynomial.eval x)).eval z = 0

/-- Specialize at the actual base coordinates. Strictness is witnessed
by the same coefficient that is used in the single-root argument. -/
theorem native_polynomial_branch : nativePolynomialBranchContract := by
  intro m I J
  rcases native_leading_root I with hall | ⟨P, hP, hd, ha, lift⟩
  · left
    intro x hx z Q hQ
    have hm : Q.map (MvPolynomial.eval x) = 0 := by
      ext n
      rw [coeff_map, coeff_zero, hx _ (hall Q hQ n)]
    rw [hm, eval_zero]
  right
  refine ⟨P, hP, hd, lt_iff_le_not_ge.mpr ⟨le_sup_left, ?_⟩, ?_⟩
  · intro h
    apply ha
    exact (sup_le_iff.mp h).2 (Ideal.subset_span (Set.mem_singleton _))
  · exact fun x => lift (MvPolynomial.eval x)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_polynomial_branch))

end DifferentialGeometry.PDE.RicciFlow
end
