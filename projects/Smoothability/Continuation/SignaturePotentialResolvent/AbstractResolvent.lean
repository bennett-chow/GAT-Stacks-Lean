import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Tactic

/-! # Resolvents of bounded perturbations of Hilbert-space energy forms

The energy-space inner product supplies the unperturbed form. A sufficiently
positive scalar shift makes an arbitrary bounded potential coercive. Symmetry
of the potential gives a self-adjoint resolvent; compactness of the inclusion
makes that resolvent compact. No elliptic regularity is asserted here.
-/
noncomputable section
open scoped RealInnerProductSpace
namespace IndexTheory.Analysis
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The shifted energy form for a bounded potential on the ambient Hilbert space. -/
def shiftedPotentialForm (j : V →L[ℝ] H) (W : H →L[ℝ] H) (c : ℝ) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  innerSL ℝ + (innerSL ℝ).bilinearComp (W.comp j) j +
    (c - 1) • (innerSL ℝ).bilinearComp j j

@[simp] theorem shiftedPotentialForm_apply (j : V →L[ℝ] H) (W : H →L[ℝ] H)
    (c : ℝ) (u v : V) :
    shiftedPotentialForm j W c u v =
      ⟪u, v⟫ + ⟪W (j u), j v⟫ + (c - 1) * ⟪j u, j v⟫ := rfl

/-- The lower bound is derived from the norm of the potential, independently of
any compactness or injectivity assumption on the inclusion. -/
theorem norm_sq_le_shiftedPotentialForm (j : V →L[ℝ] H) (W : H →L[ℝ] H)
    {c : ℝ} (hc : ‖W‖ + 1 ≤ c) (u : V) :
    ‖u‖ ^ 2 ≤ shiftedPotentialForm j W c u u := by
  have hb : - (‖W‖ * ‖j u‖ ^ 2) ≤ ⟪W (j u), j u⟫ := by
    have h₁ := neg_le_abs (⟪W (j u), j u⟫)
    have h₂ := abs_real_inner_le_norm (W (j u)) (j u)
    have h₃ := mul_le_mul_of_nonneg_right (W.le_opNorm (j u)) (norm_nonneg (j u))
    nlinarith
  rw [shiftedPotentialForm_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖j u‖, mul_nonneg (show 0 ≤ c - 1 - ‖W‖ by linarith)
    (sq_nonneg ‖j u‖)]

theorem shiftedPotentialForm_isCoercive (j : V →L[ℝ] H) (W : H →L[ℝ] H)
    {c : ℝ} (hc : ‖W‖ + 1 ≤ c) : IsCoercive (shiftedPotentialForm j W c) := by
  refine ⟨1, zero_lt_one, fun u => ?_⟩
  simpa only [one_mul, pow_two] using norm_sq_le_shiftedPotentialForm j W hc u

theorem shiftedPotentialForm_symm (j : V →L[ℝ] H) (W : H →L[ℝ] H)
    (hW : W.toLinearMap.IsSymmetric) (c : ℝ) (u v : V) :
    shiftedPotentialForm j W c u v = shiftedPotentialForm j W c v u := by
  simp only [shiftedPotentialForm_apply]
  have hw : ⟪W (j u), j v⟫ = ⟪j u, W (j v)⟫ := hW _ _
  rw [hw, real_inner_comm (W (j v)) (j u),
    real_inner_comm v u, real_inner_comm (j v) (j u)]

variable [CompleteSpace V] [CompleteSpace H]

/-- The actual variational solution, obtained from Lax–Milgram for the derived
coercive form. Its codomain is the energy space. -/
def shiftedPotentialSolution (j : V →L[ℝ] H) (W : H →L[ℝ] H)
    {c : ℝ} (hc : ‖W‖ + 1 ≤ c) : H →L[ℝ] V :=
  ((shiftedPotentialForm_isCoercive j W hc).continuousLinearEquivOfBilin.symm.toContinuousLinearMap
    ).comp j.adjoint

/-- The solution satisfies the prescribed weak equation for every energy test. -/
theorem shiftedPotentialSolution_spec (j : V →L[ℝ] H) (W : H →L[ℝ] H)
    {c : ℝ} (hc : ‖W‖ + 1 ≤ c) (f : H) (v : V) :
    shiftedPotentialForm j W c (shiftedPotentialSolution j W hc f) v = ⟪f, j v⟫ := by
  rw [← IsCoercive.continuousLinearEquivOfBilin_apply
    (shiftedPotentialForm_isCoercive j W hc)]
  simp only [shiftedPotentialSolution, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.adjoint_inner_left]

/-- Uniqueness holds among all energy-space solutions of the weak equation. -/
theorem shiftedPotentialSolution_unique (j : V →L[ℝ] H) (W : H →L[ℝ] H)
    {c : ℝ} (hc : ‖W‖ + 1 ≤ c) (f : H) (u : V)
    (hu : ∀ v, shiftedPotentialForm j W c u v = ⟪f, j v⟫) :
    u = shiftedPotentialSolution j W hc f := by
  apply (shiftedPotentialForm_isCoercive j W hc).continuousLinearEquivOfBilin.injective
  apply ext_inner_right ℝ
  intro v
  rw [IsCoercive.continuousLinearEquivOfBilin_apply,
    IsCoercive.continuousLinearEquivOfBilin_apply, hu,
    shiftedPotentialSolution_spec]

/-- At zero potential and unit shift, the construction recovers the ordinary
Riesz solution for the inclusion. -/
theorem shiftedPotentialSolution_zero_one (j : V →L[ℝ] H) :
    shiftedPotentialSolution j 0 (c := 1) (by simp) = j.adjoint := by
  ext f
  symm
  apply shiftedPotentialSolution_unique
  intro v
  simp only [shiftedPotentialForm_apply, zero_apply,
    inner_zero_left, sub_self, zero_mul, add_zero]
  exact j.adjoint_inner_left v f

/-- The shifted resolvent on the ambient Hilbert space. -/
def shiftedPotentialResolvent (j : V →L[ℝ] H) (W : H →L[ℝ] H)
    {c : ℝ} (hc : ‖W‖ + 1 ≤ c) : H →L[ℝ] H :=
  j.comp (shiftedPotentialSolution j W hc)

theorem shiftedPotentialResolvent_isCompactOperator (j : V →L[ℝ] H)
    (hj : IsCompactOperator j) (W : H →L[ℝ] H) {c : ℝ} (hc : ‖W‖ + 1 ≤ c) :
    IsCompactOperator (shiftedPotentialResolvent j W hc) :=
  hj.comp_clm (shiftedPotentialSolution j W hc)

/-- A symmetric bounded potential produces a self-adjoint ambient resolvent. -/
theorem shiftedPotentialResolvent_isSelfAdjoint (j : V →L[ℝ] H) (W : H →L[ℝ] H)
    (hW : W.toLinearMap.IsSymmetric) {c : ℝ} (hc : ‖W‖ + 1 ≤ c) :
    IsSelfAdjoint (shiftedPotentialResolvent j W hc) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f h
  change ⟪j (shiftedPotentialSolution j W hc f), h⟫ =
    ⟪f, j (shiftedPotentialSolution j W hc h)⟫
  rw [real_inner_comm h _, ← shiftedPotentialSolution_spec,
    shiftedPotentialForm_symm j W hW, shiftedPotentialSolution_spec]

/-- Positivity follows from the coercive energy identity. -/
theorem shiftedPotentialResolvent_inner_nonneg (j : V →L[ℝ] H) (W : H →L[ℝ] H)
    {c : ℝ} (hc : ‖W‖ + 1 ≤ c) (f : H) :
    0 ≤ ⟪f, shiftedPotentialResolvent j W hc f⟫ := by
  change 0 ≤ ⟪f, j (shiftedPotentialSolution j W hc f)⟫
  rw [← shiftedPotentialSolution_spec j W hc f]
  exact (sq_nonneg _).trans (norm_sq_le_shiftedPotentialForm j W hc _)

/-- Dense inclusion excludes a kernel in the resolvent. -/
theorem shiftedPotentialResolvent_injective (j : V →L[ℝ] H) (hj : DenseRange j)
    (W : H →L[ℝ] H) {c : ℝ} (hc : ‖W‖ + 1 ≤ c) :
    Function.Injective (shiftedPotentialResolvent j W hc) := by
  apply (shiftedPotentialResolvent j W hc).ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro f hf
  have hz : shiftedPotentialSolution j W hc f = 0 := by
    have hb := norm_sq_le_shiftedPotentialForm j W hc
      (shiftedPotentialSolution j W hc f)
    rw [shiftedPotentialSolution_spec] at hb
    change j (shiftedPotentialSolution j W hc f) = 0 at hf
    rw [hf, inner_zero_right] at hb
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (shiftedPotentialSolution j W hc f)])
  have hi : ∀ v : V, ⟪f, j v⟫ = 0 := by
    intro v
    rw [← shiftedPotentialSolution_spec j W hc f, hz]
    simp
  have hall : ∀ y : H, ⟪f, y⟫ = 0 := by
    intro y
    exact hj.induction_on y (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hi
  exact (inner_self_eq_zero.mp (hall f))

end IndexTheory.Analysis
end
