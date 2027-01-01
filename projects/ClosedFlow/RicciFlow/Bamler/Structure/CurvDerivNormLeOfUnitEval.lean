/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowCurvatureInterpolationChildren

/-! # The fibre norm of `∇^k Rm` from its values on unit tuples

Proof of child I1c, `CurvDerivNormLeOfUnitEvalStatement`, of
`RowCurvatureInterpolationChildren.lean`. In a `g`-orthonormal basis `e` of `T_x M`
(`exists_orthonormal_basis`), `normSq0S_identity_eq_sum_sq` writes `|∇^k Rm|²` as the sum of
the `n^{k+4}` squared components `∇^k Rm(e_{i₁}, …, e_{i_{k+4}})²`, each at most `B²`.
If `B < 0` there is no unit tuple, so `n = 0`, the sum is empty and both sides vanish.
-/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child I1c proved.** A bound `B` on `|∇^k Rm(u)|` over `g`-unit tuples `u` gives
`|∇^k Rm| ≤ √(n^{k+4}) B` with `n = dim E`, by orthonormal expansion of the fibre norm. -/
theorem curvDerivNormLeOfUnitEval : CurvDerivNormLeOfUnitEvalStatement.{u} E := by
  intro M _ _ _ _ _ g k x B hB
  classical
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (I := 𝓘(ℝ, E)) g x
  have hnE : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = Module.finrank ℝ E := rfl
  have hsq : curvDerivNormSq k g x =
      ∑ slots : Fin (k + 4) → Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)),
        (curvCovDeriv g k x (fun a => basis (slots a))) ^ 2 := by
    rw [curvDerivNormSq, normSq0S_identity_eq_sum_sq g x (k + 4) basis
      (metricInverseInBasis_of_orthonormal g basis hON)]
    rfl
  have hcomp : ∀ slots : Fin (k + 4) → Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)),
      |curvCovDeriv g k x (fun a => basis (slots a))| ≤ B :=
    fun slots => hB _ fun a => by simpa using hON (slots a) (slots a)
  by_cases hB0 : 0 ≤ B
  · have hle : curvDerivNormSq k g x ≤ (Module.finrank ℝ E : ℝ) ^ (k + 4) * B ^ 2 := by
      rw [hsq]
      calc ∑ slots : Fin (k + 4) → Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)),
            (curvCovDeriv g k x (fun a => basis (slots a))) ^ 2
          ≤ ∑ _slots : Fin (k + 4) → Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)),
              B ^ 2 := by
            refine Finset.sum_le_sum fun slots _ => ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcomp slots) 2
        _ = (Module.finrank ℝ E : ℝ) ^ (k + 4) * B ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul, hnE]
            push_cast
            ring
    calc curvDerivNorm k g x = Real.sqrt (curvDerivNormSq k g x) := rfl
      _ ≤ Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (k + 4) * B ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (k + 4)) * B := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hB0]
  · have hn0 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 0 := by
      by_contra h
      exact hB0 ((abs_nonneg _).trans (hcomp fun _ => ⟨0, Nat.pos_of_ne_zero h⟩))
    have hsq0 : curvDerivNormSq k g x = 0 := by
      rw [hsq]
      refine Finset.sum_eq_zero fun slots _ => ?_
      exact absurd (slots 0).isLt (by omega)
    have hn0E : Module.finrank ℝ E = 0 := hnE ▸ hn0
    simp [curvDerivNorm, hsq0, hn0E]

end RicciFlow.Bamler.Structure
