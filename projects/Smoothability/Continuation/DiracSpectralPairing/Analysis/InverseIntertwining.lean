import Continuation.DiracSpectralPairing.Analysis.WeakEnergyPairing

/-! Inverse laws for an equivalence represented by fixed actual maps. -/
namespace Smoothability.DiracSpectralPairing
variable {U V H : Type*} [AddCommGroup H] [Module ℂ H]

/-- A scaled forward representation determines the inverse representation. -/
theorem inverse_scaled (e : U ≃ V) (A : U → H) (B : V → H)
    (r : ℂ) (hr : r ≠ 0) (h : ∀ u, B (e u) = r • A u) (v : V) :
    A (e.symm v) = r⁻¹ • B v := by
  have hv := h (e.symm v)
  rw [Equiv.apply_symm_apply] at hv
  rw [hv, smul_smul, inv_mul_cancel₀ hr, one_smul]

omit [AddCommGroup H] [Module ℂ H] in
/-- The unscaled representation identifies the opposite value of the inverse. -/
theorem inverse_value (e : U ≃ V) (A : U → H) (B : V → H)
    (h : ∀ u, B (e u) = A u) (v : V) : A (e.symm v) = B v := by
  have hv := h (e.symm v)
  rw [Equiv.apply_symm_apply] at hv
  exact hv.symm
end Smoothability.DiracSpectralPairing
