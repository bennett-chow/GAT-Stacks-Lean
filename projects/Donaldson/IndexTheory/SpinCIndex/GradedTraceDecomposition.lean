import Mathlib.LinearAlgebra.Trace
import Mathlib.Basic.Complex.Basic

/-!
# Complex graded trace and the original chiral blocks

The identity uses the same endomorphism and the supplied splitting maps. It is
valid even when the endomorphism has off-diagonal blocks: those blocks do not
contribute to its chirality-inserted trace. In the spinor application, the
splitting equation must be proved for the original chirality and chiral fibers.
-/

noncomputable section

namespace IndexTheory.SpinCIndex

section Splitting

variable {F Fp Fm : Type*}
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup Fp] [Module ℂ Fp] [FiniteDimensional ℂ Fp]
  [AddCommGroup Fm] [Module ℂ Fm] [FiniteDimensional ℂ Fm]

/-- The complex trace with the same chirality is exactly the difference of the
same operator's two projected complex chiral traces. No real trace occurs. -/
theorem trace_chirality_mul_of_split
    (jp : Fp →ₗ[ℂ] F) (pp : F →ₗ[ℂ] Fp)
    (jm : Fm →ₗ[ℂ] F) (pm : F →ₗ[ℂ] Fm)
    (Γ T : F →ₗ[ℂ] F) (hΓ : Γ = jp.comp pp - jm.comp pm) :
    LinearMap.trace ℂ F (Γ * T) =
      LinearMap.trace ℂ Fp (pp.comp (T.comp jp)) -
      LinearMap.trace ℂ Fm (pm.comp (T.comp jm)) := by
  rw [hΓ, sub_mul, map_sub]
  congr 1
  · simpa only [Module.End.mul_eq_comp, LinearMap.comp_assoc] using
      LinearMap.trace_comp_comm' (pp.comp T) jp
  · simpa only [Module.End.mul_eq_comp, LinearMap.comp_assoc] using
      LinearMap.trace_comp_comm' (pm.comp T) jm

end Splitting

section InsertedTrace

variable {F G : Type*} [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]

/-- The inserted complex trace kills an ordinary commutator when its grading
commutes with the first factor. This is the field identity needed to pass
from trace-free curvature to a closed scalar connection one-form. -/
theorem trace_chirality_commutator_of_commute
    (Γ A B : F →ₗ[ℂ] F) (hΓ : Commute Γ A) :
    LinearMap.trace ℂ F (Γ * (A * B - B * A)) = 0 := by
  rw [mul_sub, map_sub]
  apply sub_eq_zero.mpr
  calc
    LinearMap.trace ℂ F (Γ * (A * B)) = LinearMap.trace ℂ F (A * (Γ * B)) := by
      rw [← mul_assoc, hΓ.eq, mul_assoc]
    _ = LinearMap.trace ℂ F ((Γ * B) * A) := LinearMap.trace_mul_comm ℂ _ _
    _ = LinearMap.trace ℂ F (Γ * (B * A)) := by rw [mul_assoc]

/-- Conjugating both the grading and the same endomorphism preserves the
complex inserted trace. A geometric frame comparison must identify both maps. -/
theorem trace_chirality_conj (e : F ≃ₗ[ℂ] G) (Γ T : F →ₗ[ℂ] F) :
    LinearMap.trace ℂ G (e.conj Γ * e.conj T) = LinearMap.trace ℂ F (Γ * T) := by
  have h : e.conj Γ * e.conj T = e.conj (Γ * T) := by
    ext x
    simp [LinearEquiv.conj_apply, Module.End.mul_eq_comp]
  rw [h, LinearMap.trace_conj']

end InsertedTrace

end IndexTheory.SpinCIndex
