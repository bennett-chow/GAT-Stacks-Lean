/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Tactic

/-! # The derivative of a parameter-dependent fixed point -/
noncomputable section
open Filter
open scoped Topology
namespace RicciFlow.Analysis.FixedPointDerivative
variable {S X : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

-- BEGIN READER inverse_of_contraction
theorem inverse_of_contraction (B : X →L[ℝ] X) (h : ‖B‖ < 1) :
    ((1 : X →L[ℝ] X) - B).IsInvertible := by
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one h
  exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ X u, hu⟩
-- END READER inverse_of_contraction

def parameterPart (D : S × X →L[ℝ] X) : S →L[ℝ] X := D.comp (.inl ℝ S X)
def statePart (D : S × X →L[ℝ] X) : X →L[ℝ] X := D.comp (.inr ℝ S X)

-- BEGIN READER local_fixed_point_derivative
theorem local_fixed_point_derivative (Ψ : S × X → X) (D : S × X →L[ℝ] X) (p : S × X)
    (hΨ : HasStrictFDerivAt Ψ D p) (hp : Ψ p = p.2) (hB : ‖statePart D‖ < 1) :
    ∃ v : S → X, v p.1 = p.2 ∧
      (∀ᶠ q in 𝓝 p, Ψ q = q.2 ↔ v q.1 = q.2) ∧
      (∀ᶠ s in 𝓝 p.1, Ψ (s, v s) = v s) ∧
      HasStrictFDerivAt v
        (((1 : X →L[ℝ] X) - statePart D).inverse.comp (parameterPart D)) p.1 := by
  let F := fun q : S × X => q.2 - Ψ q
  let L := ContinuousLinearMap.snd ℝ S X - D
  have hf : HasStrictFDerivAt F L p :=
    (ContinuousLinearMap.snd ℝ S X).hasStrictFDerivAt.fun_sub hΨ
  have h₁ : L.comp (.inl ℝ S X) = -parameterPart D := by ext u; simp [L, parameterPart]
  have h₂ : L.comp (.inr ℝ S X) = 1 - statePart D := by ext u; simp [L, statePart]
  have hi : (L.comp (.inr ℝ S X)).IsInvertible := h₂ ▸ inverse_of_contraction _ hB
  let v := hf.implicitFunctionOfProdDomain hi
  have graph : ∀ᶠ q in 𝓝 p, Ψ q = q.2 ↔ v q.1 = q.2 := by
    filter_upwards [hf.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi] with q hq
    simpa [F, hp, sub_eq_zero, eq_comm] using hq
  refine ⟨v, (graph.self_of_nhds.mp hp), graph, ?_, ?_⟩
  · filter_upwards [hf.eventually_apply_implicitFunctionOfProdDomain hi] with s hs
    apply Eq.symm
    apply sub_eq_zero.mp
    simpa only [F, hp, sub_self] using hs
  · have hd := hf.hasStrictFDerivAt_implicitFunctionOfProdDomain hi
    simpa [h₁, h₂, v] using hd
-- END READER local_fixed_point_derivative

-- BEGIN READER sine_fixed_point
theorem sine_fixed_point :
    ∃ v : ℝ → ℝ, v 0 = 0 ∧ (∀ᶠ s in 𝓝 0, v s = s + Real.sin (v s) / 2) ∧
      HasDerivAt v 2 0 := by
  let F : ℝ → ℝ := fun x => x - Real.sin x / 2
  have hd : HasStrictDerivAt F (1 / 2 : ℝ) 0 := by
    convert (hasStrictDerivAt_id (0 : ℝ)).sub
      ((Real.hasStrictDerivAt_sin 0).div_const 2) using 1
    · rfl
    · norm_num
  have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
  let v := hd.localInverse F (1 / 2) 0 hne
  have hz : F 0 = 0 := by simp [F]
  have hfix := hd.eventually_right_inverse hne
  have der := hd.to_localInverse hne
  refine ⟨v, ?_, ?_, ?_⟩
  · change hd.localInverse F (1/2) 0 hne 0 = 0
    have hi := (hd.eventually_left_inverse hne).self_of_nhds
    simpa only [hz] using hi
  · rw [hz] at hfix
    filter_upwards [hfix] with s hs
    change v s - Real.sin (v s) / 2 = s at hs
    linarith
  · simpa [v, hz] using der.hasDerivAt
-- END READER sine_fixed_point


end RicciFlow.Analysis.FixedPointDerivative
