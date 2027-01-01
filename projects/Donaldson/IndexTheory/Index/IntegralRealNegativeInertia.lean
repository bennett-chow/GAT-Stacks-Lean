import IndexTheory.Index.IntegralRealTensorDefinite
import Mathlib.Tactic.Linter

/-! The real tensor extension of an actually negative integral form has
positive inertia zero and negative inertia equal to the original integral
rank. Rank zero is included. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
namespace IndexTheory.Index.IntegralRealNegativeInertia
open Module TensorProduct
open scoped TensorProduct
open IndexTheory.Donaldson IntegralRealTensorDefinite

theorem sigPos_eq_zero_of_nonpos {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (Q : QuadraticForm ℝ W) (hQ : ∀ x, Q x ≤ 0) :
    sigPos Q = 0 := by
  have h := QuadraticForm.sigPos_add_finrank_le_of_nonpos
    (V := (⊤ : Submodule ℝ W)) (fun x _ => hQ x)
  simp only [finrank_top] at h
  omega

theorem negative_inertia {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (Q : QuadraticForm ℝ W) (hQ : (-Q).PosDef) :
    sigPos Q = 0 ∧ sigNeg Q = Module.finrank ℝ W := by
  constructor
  · apply sigPos_eq_zero_of_nonpos Q
    intro x
    by_cases hx : x = 0
    · simp only [hx,map_zero,le_refl]
    · have h := hQ x hx
      change 0 < -Q x at h
      linarith
  · apply le_antisymm (show sigNeg Q ≤ Module.finrank ℝ W by
      simpa only [sigPos_neg] using sigPos_le_finrank (-Q))
    have ht : ((-Q).restrict (⊤ : Submodule ℝ W)).PosDef := by
      intro x hx
      exact hQ x.val (fun h => hx (Subtype.ext h))
    simpa only [finrank_top] using le_sigNeg_of_negDef Q ht

variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module ℤ V]
  (b : Basis ι ℤ V) (B : LinearMap.BilinForm ℤ V)

include b in
theorem negative_baseChange_inertia (hS : B.IsSymm) (hP : PositiveDefinite (-B)) :
    sigPos (B.baseChange ℝ).toQuadraticMap = 0 ∧
      sigNeg (B.baseChange ℝ).toQuadraticMap = Module.finrank ℤ V := by
  let : FiniteDimensional ℝ (ℝ ⊗[ℤ] V) := (b.baseChange ℝ).finiteDimensional_of_finite
  have h := negative_inertia (B.baseChange ℝ).toQuadraticMap
    (baseChange_negative b B hS hP)
  refine ⟨h.1,h.2.trans ?_⟩
  rw [Module.finrank_eq_card_basis (b.baseChange ℝ),Module.finrank_eq_card_basis b]

end IndexTheory.Index.IntegralRealNegativeInertia
#lint- only unusedArguments simpNF checkType synTaut
