import DifferentialGeometry.Tensor.Alternating.Composition
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring

/-! # Normalized alternation of a tensor skew in its last two slots -/

noncomputable section

namespace ContinuousMultilinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Three times normalized alternation is the cyclic sum when the last
pair is alternating. This is the one-form wedge two-form convention. -/
theorem three_alternatization_apply_of_skew
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ)
    (hT : ∀ a b c, T ![a, c, b] = -T ![a, b, c]) (X Y Z : E) :
    (3 : ℝ) * alternatizationCLM T ![X, Y, Z] =
      T ![X, Y, Z] + T ![Y, Z, X] + T ![Z, X, Y] := by
  classical
  let e : Fin 6 ≃ Equiv.Perm (Fin 3) := Equiv.ofBijective
    (![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
       Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1]) (by decide)
  have hc : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  simp only [alternatizationCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, ContinuousAlternatingMap.smul_apply,
    alternatization_apply_apply, hc]
  rw [← (Fintype.sum_equiv e _ _ (fun i => rfl))]
  rw [Fin.sum_univ_six]
  have h01 : ![X, Y, Z] ∘ Equiv.swap (0 : Fin 3) 1 = ![Y, X, Z] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  have h02 : ![X, Y, Z] ∘ Equiv.swap (0 : Fin 3) 2 = ![Z, Y, X] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  have h12 : ![X, Y, Z] ∘ Equiv.swap (1 : Fin 3) 2 = ![X, Z, Y] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  have h012 : ![X, Y, Z] ∘ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) = ![Y, Z, X] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  have h120 : ![X, Y, Z] ∘ (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) = ![Z, X, Y] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  simp only [Equiv.Perm.coe_mul] at h012 h120
  norm_num [e, h01, h02, h12, h012, h120, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap]
  rw [hT X Y Z, hT Z X Y, hT Y Z X]
  ring

end ContinuousMultilinearMap
