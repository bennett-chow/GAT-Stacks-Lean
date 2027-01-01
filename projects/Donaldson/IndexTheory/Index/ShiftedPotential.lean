import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A coercive realization of a bounded potential

`E` is an energy Hilbert space and `J : E →L[ℝ] F` is its inclusion into
the ambient real Hilbert space. The energy inner product may already contain
the usual positive scalar shift. Adding `V + ‖V‖ id` preserves coercivity with
constant one. The construction below produces the weak solution operator;
no elliptic regularity or identification with a differential operator is assumed.
-/

noncomputable section

namespace IndexTheory.Index

open scoped InnerProduct InnerProductSpace RealInnerProductSpace

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A bounded potential shifted by its operator norm. -/
def shiftedPotential (V : F →L[ℝ] F) : F →L[ℝ] F :=
  V + ‖V‖ • ContinuousLinearMap.id ℝ F

@[simp] theorem shiftedPotential_apply (V : F →L[ℝ] F) (z : F) :
    shiftedPotential V z = V z + ‖V‖ • z := rfl

/-- The norm shift makes the real quadratic form nonnegative, even before
assuming that the potential is symmetric. -/
theorem shiftedPotential_nonnegative (V : F →L[ℝ] F) (z : F) :
    0 ≤ ⟪shiftedPotential V z, z⟫_ℝ := by
  have h₁ := real_inner_le_norm (- V z) z
  have h₂ := mul_le_mul_of_nonneg_right (V.le_opNorm z) (norm_nonneg z)
  rw [inner_neg_left, norm_neg] at h₁
  simp only [shiftedPotential_apply, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  nlinarith

variable {P : Type*} [SeminormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- A symmetric bounded potential on a dense pre-Hilbert core induces a
selfadjoint potential on its Hilbert completion. -/
theorem completedPotential_isSelfAdjoint (V : P →L[ℝ] P)
    (hV : V.toLinearMap.IsSymmetric) : IsSelfAdjoint V.completion := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  refine UniformSpace.Completion.induction_on₂ u v ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro x y
    simpa using hV x y

theorem completedPotential_norm_le (V : P →L[ℝ] P) {C : ℝ}
    (hC : 0 ≤ C) (hV : ∀ u, ‖V u‖ ≤ C * ‖u‖) : ‖V.completion‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  refine UniformSpace.Completion.induction_on u ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · intro x
    simpa using hV x

variable [CompleteSpace E] [CompleteSpace F]

/-- The perturbed energy form, represented as a continuous bilinear map. -/
def potentialEnergyForm (J : E →L[ℝ] F) (V : F →L[ℝ] F) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ).comp (ContinuousLinearMap.id ℝ E +
    J.adjoint.comp ((shiftedPotential V).comp J))

@[simp] theorem potentialEnergyForm_apply (J : E →L[ℝ] F) (V : F →L[ℝ] F)
    (u v : E) :
    potentialEnergyForm J V u v =
      ⟪u, v⟫_ℝ + ⟪shiftedPotential V (J u), J v⟫_ℝ := by
  simp only [potentialEnergyForm, ContinuousLinearMap.comp_apply,
    add_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    inner_add_left, ContinuousLinearMap.adjoint_inner_left]

theorem potentialEnergyForm_lower_bound (J : E →L[ℝ] F) (V : F →L[ℝ] F)
    (u : E) : ‖u‖ ^ 2 ≤ potentialEnergyForm J V u u := by
  rw [potentialEnergyForm_apply, real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_right (shiftedPotential_nonnegative V (J u))

theorem potentialEnergyForm_isCoercive (J : E →L[ℝ] F) (V : F →L[ℝ] F) :
    IsCoercive (potentialEnergyForm J V) := by
  refine ⟨1, zero_lt_one, fun u => ?_⟩
  simpa [pow_two] using potentialEnergyForm_lower_bound J V u

/-- The Lax--Milgram realization of the perturbed energy form. -/
def potentialEnergyEquiv (J : E →L[ℝ] F) (V : F →L[ℝ] F) : E ≃L[ℝ] E :=
  (potentialEnergyForm_isCoercive J V).continuousLinearEquivOfBilin

@[simp] theorem potentialEnergyEquiv_inner (J : E →L[ℝ] F) (V : F →L[ℝ] F)
    (u v : E) :
    ⟪potentialEnergyEquiv J V u, v⟫_ℝ = potentialEnergyForm J V u v :=
  IsCoercive.continuousLinearEquivOfBilin_apply _ u v

/-- The weak solution in the energy space for an ambient-space right-hand side. -/
def potentialWeakSolution (J : E →L[ℝ] F) (V : F →L[ℝ] F) : F →L[ℝ] E :=
  (potentialEnergyEquiv J V).symm.toContinuousLinearMap.comp J.adjoint

/-- The defining weak equation is a theorem about the produced solution. -/
theorem potentialWeakSolution_equation (J : E →L[ℝ] F) (V : F →L[ℝ] F)
    (f : F) (v : E) :
    potentialEnergyForm J V (potentialWeakSolution J V f) v = ⟪f, J v⟫_ℝ := by
  rw [← potentialEnergyEquiv_inner]
  simp [potentialWeakSolution, ContinuousLinearMap.adjoint_inner_left]

theorem potentialWeakSolution_unique (J : E →L[ℝ] F) (V : F →L[ℝ] F)
    (f : F) (u : E)
    (hu : ∀ v, potentialEnergyForm J V u v = ⟪f, J v⟫_ℝ) :
    u = potentialWeakSolution J V f := by
  apply (potentialEnergyEquiv J V).injective
  apply ext_inner_right ℝ
  intro v
  simp only [potentialEnergyEquiv_inner, hu, potentialWeakSolution_equation]

/-- The coercivity constant one gives an explicit energy estimate. -/
theorem potentialWeakSolution_norm_le (J : E →L[ℝ] F) (V : F →L[ℝ] F) (f : F) :
    ‖potentialWeakSolution J V f‖ ≤ ‖J‖ * ‖f‖ := by
  let u := potentialWeakSolution J V f
  have h₁ := potentialEnergyForm_lower_bound J V u
  rw [potentialWeakSolution_equation] at h₁
  have h₂ := real_inner_le_norm f (J u)
  have h₃ := mul_le_mul_of_nonneg_left (J.le_opNorm u) (norm_nonneg f)
  by_cases hu : ‖u‖ = 0
  · change ‖u‖ ≤ _
    rw [hu]
    positivity
  · have hpos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    change ‖u‖ ≤ _
    nlinarith

theorem potentialEnergyForm_symmetric (J : E →L[ℝ] F) (V : F →L[ℝ] F)
    (hV : V.toLinearMap.IsSymmetric) (u v : E) :
    potentialEnergyForm J V u v = potentialEnergyForm J V v u := by
  simp only [potentialEnergyForm_apply, shiftedPotential_apply, inner_add_left,
    real_inner_smul_left]
  have h := hV (J u) (J v)
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [h, real_inner_comm (J u) (V (J v)), real_inner_comm (J u) (J v),
    real_inner_comm u v]

/-- The bounded ambient-space resolvent associated to the shifted form. -/
def potentialResolvent (J : E →L[ℝ] F) (V : F →L[ℝ] F) : F →L[ℝ] F :=
  J.comp (potentialWeakSolution J V)

@[simp] theorem potentialResolvent_apply (J : E →L[ℝ] F) (V : F →L[ℝ] F)
    (f : F) : potentialResolvent J V f = J (potentialWeakSolution J V f) := rfl

theorem potentialResolvent_isCompactOperator (J : E →L[ℝ] F) (V : F →L[ℝ] F)
    (hJ : IsCompactOperator J) : IsCompactOperator (potentialResolvent J V) :=
  hJ.comp_clm (potentialWeakSolution J V)

theorem potentialResolvent_inner_self (J : E →L[ℝ] F) (V : F →L[ℝ] F) (f : F) :
    ⟪potentialResolvent J V f, f⟫_ℝ =
      potentialEnergyForm J V (potentialWeakSolution J V f) (potentialWeakSolution J V f) := by
  rw [potentialWeakSolution_equation, potentialResolvent_apply, real_inner_comm]

theorem potentialResolvent_nonnegative (J : E →L[ℝ] F) (V : F →L[ℝ] F) (f : F) :
    0 ≤ ⟪potentialResolvent J V f, f⟫_ℝ := by
  rw [potentialResolvent_inner_self]
  exact (sq_nonneg _).trans (potentialEnergyForm_lower_bound J V _)

theorem potentialResolvent_isSelfAdjoint (J : E →L[ℝ] F) (V : F →L[ℝ] F)
    (hV : V.toLinearMap.IsSymmetric) : IsSelfAdjoint (potentialResolvent J V) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f h
  change ⟪potentialResolvent J V f, h⟫_ℝ = ⟪f, potentialResolvent J V h⟫_ℝ
  calc
    ⟪potentialResolvent J V f, h⟫_ℝ = ⟪h, J (potentialWeakSolution J V f)⟫_ℝ :=
      real_inner_comm _ _
    _ = potentialEnergyForm J V (potentialWeakSolution J V h)
        (potentialWeakSolution J V f) := (potentialWeakSolution_equation J V h _).symm
    _ = potentialEnergyForm J V (potentialWeakSolution J V f)
        (potentialWeakSolution J V h) := potentialEnergyForm_symmetric J V hV _ _
    _ = ⟪f, potentialResolvent J V h⟫_ℝ := potentialWeakSolution_equation J V f _

theorem potentialResolvent_norm_le (J : E →L[ℝ] F) (V : F →L[ℝ] F) (f : F) :
    ‖potentialResolvent J V f‖ ≤ ‖J‖ ^ 2 * ‖f‖ := by
  calc
    ‖potentialResolvent J V f‖ ≤ ‖J‖ * ‖potentialWeakSolution J V f‖ := J.le_opNorm _
    _ ≤ ‖J‖ * (‖J‖ * ‖f‖) :=
      mul_le_mul_of_nonneg_left (potentialWeakSolution_norm_le J V f) (norm_nonneg J)
    _ = ‖J‖ ^ 2 * ‖f‖ := by ring

/-- Density of the energy-space inclusion makes the resolvent faithful.
No injectivity assumption on `J` is needed for this conclusion. -/
theorem potentialResolvent_injective (J : E →L[ℝ] F) (V : F →L[ℝ] F)
    (hJ : DenseRange J) : Function.Injective (potentialResolvent J V) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h₁ := potentialEnergyForm_lower_bound J V (potentialWeakSolution J V f)
  rw [← potentialResolvent_inner_self, hf, inner_zero_left] at h₁
  have hu : potentialWeakSolution J V f = 0 := by
    have hn : ‖potentialWeakSolution J V f‖ = 0 := by nlinarith [norm_nonneg (potentialWeakSolution J V f)]
    exact norm_eq_zero.mp hn
  apply hJ.eq_zero_of_inner_left ℝ
  intro v
  rw [← potentialWeakSolution_equation J V f v, hu]
  simp

end IndexTheory.Index
