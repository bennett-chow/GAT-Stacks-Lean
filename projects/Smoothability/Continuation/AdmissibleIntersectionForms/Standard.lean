import Smoothability.Realization.UnitDiagonalMatching

/-! Constant unit coordinates for either sign on the original integral module. -/
noncomputable section
open IndexTheory.Donaldson LinearMap.BilinForm
namespace Smoothability

theorem exists_constant_diagonal_of_signedStandard {V : Type*} [AddCommGroup V] [Module ℤ V]
    (B : LinearMap.BilinForm ℤ V) (hB : IsSignedStandard B) :
    ∃ n : ℕ, ∃ ε : ℤ, IsUnit ε ∧ Nonempty
      ((integralDiagonal (fun _ : Fin n => ε)).IsometryEquiv B) := by
  rcases hB with ⟨n, e, he⟩ | ⟨n, e, he⟩
  · refine ⟨n, 1, isUnit_one,
      ⟨{ toLinearEquiv := e.symm, map_app' := ?_ }⟩⟩
    intro x y
    change B (e.symm x) (e.symm y) = integralDiagonal (fun _ : Fin n => 1) x y
    rw [he, e.apply_symm_apply, e.apply_symm_apply,
      integralDiagonal_one_eq_standardForm]
  · refine ⟨n, -1, isUnit_neg_one,
      ⟨{ toLinearEquiv := e.symm, map_app' := ?_ }⟩⟩
    intro x y
    change B (e.symm x) (e.symm y) = integralDiagonal (fun _ : Fin n => -1) x y
    rw [integralDiagonal_neg_one_eq_neg_standardForm]
    have h := congrArg Neg.neg (he (e.symm x) (e.symm y))
    simpa only [LinearMap.neg_apply, neg_neg, e.apply_symm_apply] using h

end Smoothability
