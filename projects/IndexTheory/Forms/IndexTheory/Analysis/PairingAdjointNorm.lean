import IndexTheory.Analysis.FibreTransport

/-!
# Norm bounds from pairing adjoints

For a positive-definite continuous pairing on a compact space, an operator that is the pairing
adjoint of another has comparable norm.
-/
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace IndexTheory

namespace FibreTransport

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : X → V →L[ℝ] V →L[ℝ] ℝ}

/-- **Norms of `P`-adjoint kernels are comparable.** For a positive-definite continuous pairing
on a compact space there is `C` with `‖A‖ ≤ C ‖B‖` whenever `P_x(a, A b) = P_z(B a, b)` for all
`a, b`. In particular a row bound for a `P`-transposed kernel is a column bound for the kernel. -/
theorem PosPairing.exists_norm_le_of_dual (hP : PosPairing P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x z : X) (A B' : V →L[ℝ] V),
      (∀ a b, P x a (A b) = P z (B' a) b) → ‖A‖ ≤ C * ‖B'‖ := by
  obtain ⟨b₁, hb₁⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_B hP).continuousOn
  obtain ⟨b₂, hb₂⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_Binv hP).continuousOn
  set c₁ := max b₁ 0
  set c₂ := max b₂ 0
  have hB : ∀ x, ‖B hP x‖ ≤ c₁ := fun x => (hb₁ x (mem_univ x)).trans (le_max_left _ _)
  have hBi : ∀ x, ‖Binv hP x‖ ≤ c₂ := fun x => (hb₂ x (mem_univ x)).trans (le_max_left _ _)
  refine ⟨c₁ ^ 2 * c₂ ^ 2, by positivity, fun x z A B' hd => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
  set v := A b
  have hv : ‖v‖ ≤ c₂ * ‖B hP x v‖ := by
    conv_lhs => rw [← Binv_B hP x v]
    exact ((Binv hP x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hBi x) (norm_nonneg _))
  have hsq : ‖B hP x v‖ ^ 2 ≤ c₁ ^ 2 * ‖B'‖ * c₂ * ‖B hP x v‖ * ‖b‖ := by
    have e1 : ‖B hP x v‖ ^ 2 = P z (B' v) b := by
      rw [← real_inner_self_eq_norm_sq, inner_B hP, hd]
    rw [e1, ← inner_B hP]
    refine (real_inner_le_norm _ _).trans ?_
    have h1 : ‖B hP z (B' v)‖ ≤ c₁ * (‖B'‖ * (c₂ * ‖B hP x v‖)) :=
      ((B hP z).le_opNorm _).trans (mul_le_mul (hB z) ((B'.le_opNorm v).trans
        (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) (norm_nonneg _) (by positivity))
    have h2 : ‖B hP z b‖ ≤ c₁ * ‖b‖ :=
      ((B hP z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _))
    calc ‖B hP z (B' v)‖ * ‖B hP z b‖ ≤ (c₁ * (‖B'‖ * (c₂ * ‖B hP x v‖))) * (c₁ * ‖b‖) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = c₁ ^ 2 * ‖B'‖ * c₂ * ‖B hP x v‖ * ‖b‖ := by ring
  have hBv : ‖B hP x v‖ ≤ c₁ ^ 2 * ‖B'‖ * c₂ * ‖b‖ := by
    by_cases h0 : ‖B hP x v‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖B hP x v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  calc ‖v‖ ≤ c₂ * ‖B hP x v‖ := hv
    _ ≤ c₂ * (c₁ ^ 2 * ‖B'‖ * c₂ * ‖b‖) := mul_le_mul_of_nonneg_left hBv (by positivity)
    _ = c₁ ^ 2 * c₂ ^ 2 * ‖B'‖ * ‖b‖ := by ring

end FibreTransport

end IndexTheory
