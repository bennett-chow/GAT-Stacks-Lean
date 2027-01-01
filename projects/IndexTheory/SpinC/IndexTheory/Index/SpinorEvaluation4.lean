import IndexTheory.Index.SpinCliffordCompatibility4
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Clifford evaluation at a fixed nonzero chiral spinor

The usual elliptic-symbol theorem fixes a nonzero real covector and varies the
spinor. The universal Seiberg–Witten linearization needs the other order: fix a
nonzero positive spinor and vary the real one-form in the determinant connection.
These maps use the actual Hermitian chiral fibers and the existing Clifford
representation. Their real, rather than complex, bijectivity is essential.

The pointwise result below is one input to universal transversality. Global
Sobolev multiplication, weak cokernel regularity, gauge fixing, unique
continuation, and Sard–Smale remain separate obligations.
-/

namespace IndexTheory.Index.Spin4
noncomputable section

/-- Real Clifford evaluation at a fixed positive spinor. -/
def positiveSpinorEvaluation (ψ : positiveSpinors) :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] negativeSpinors where
  toFun v := ⟨fiberSymbol v ψ, fiberSymbol_mem_negative v ψ.property⟩
  map_add' v w := Subtype.ext (by
    change fiberSymbol (v + w) ψ = fiberSymbol v ψ + fiberSymbol w ψ
    simpa only [ContinuousLinearMap.flip_apply, cliffordAction_apply] using
      (cliffordAction.flip (ψ : SpinorFiber)).map_add v w)
  map_smul' a v := Subtype.ext (by
    change fiberSymbol (a • v) ψ = a • fiberSymbol v ψ
    simpa only [ContinuousLinearMap.flip_apply, cliffordAction_apply, RingHom.id_apply] using
      (cliffordAction.flip (ψ : SpinorFiber)).map_smul a v)

/-- The opposite chiral evaluation, with the same real tangent domain. -/
def negativeSpinorEvaluation (ψ : negativeSpinors) :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] positiveSpinors where
  toFun v := ⟨fiberSymbol v ψ, fiberSymbol_mem_positive v ψ.property⟩
  map_add' v w := Subtype.ext (by
    change fiberSymbol (v + w) ψ = fiberSymbol v ψ + fiberSymbol w ψ
    simpa only [ContinuousLinearMap.flip_apply, cliffordAction_apply] using
      (cliffordAction.flip (ψ : SpinorFiber)).map_add v w)
  map_smul' a v := Subtype.ext (by
    change fiberSymbol (a • v) ψ = a • fiberSymbol v ψ
    simpa only [ContinuousLinearMap.flip_apply, cliffordAction_apply, RingHom.id_apply] using
      (cliffordAction.flip (ψ : SpinorFiber)).map_smul a v)

@[simp] theorem positiveSpinorEvaluation_coe (ψ : positiveSpinors)
    (v : EuclideanSpace ℝ (Fin 4)) :
    (positiveSpinorEvaluation ψ v : SpinorFiber) = fiberSymbol v ψ := rfl

@[simp] theorem negativeSpinorEvaluation_coe (ψ : negativeSpinors)
    (v : EuclideanSpace ℝ (Fin 4)) :
    (negativeSpinorEvaluation ψ v : SpinorFiber) = fiberSymbol v ψ := rfl

/-- Exact metric scaling, including the zero spinor and zero covector cases. -/
theorem positiveSpinorEvaluation_norm_sq (ψ : positiveSpinors)
    (v : EuclideanSpace ℝ (Fin 4)) :
    ‖positiveSpinorEvaluation ψ v‖ ^ 2 = ‖v‖ ^ 2 * ‖ψ‖ ^ 2 := by
  exact norm_fiberSymbol_sq v ψ

theorem negativeSpinorEvaluation_norm_sq (ψ : negativeSpinors)
    (v : EuclideanSpace ℝ (Fin 4)) :
    ‖negativeSpinorEvaluation ψ v‖ ^ 2 = ‖v‖ ^ 2 * ‖ψ‖ ^ 2 := by
  exact norm_fiberSymbol_sq v ψ

theorem finrank_real_positiveSpinors : Module.finrank ℝ positiveSpinors = 4 := by
  rw [← Module.finrank_mul_finrank ℝ ℂ positiveSpinors,
    Complex.finrank_real_complex, finrank_positiveSpinors]

theorem finrank_real_negativeSpinors : Module.finrank ℝ negativeSpinors = 4 := by
  rw [← Module.finrank_mul_finrank ℝ ℂ negativeSpinors,
    Complex.finrank_real_complex, finrank_negativeSpinors]

/-- A nonzero fixed spinor detects every nonzero real covector. -/
theorem positiveSpinorEvaluation_injective {ψ : positiveSpinors} (hψ : ψ ≠ 0) :
    Function.Injective (positiveSpinorEvaluation ψ) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro v hv
  have h := positiveSpinorEvaluation_norm_sq ψ v
  rw [hv, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
  have hvn : ‖v‖ ^ 2 = 0 :=
    (mul_eq_zero.mp h.symm).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ))
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hvn)

theorem negativeSpinorEvaluation_injective {ψ : negativeSpinors} (hψ : ψ ≠ 0) :
    Function.Injective (negativeSpinorEvaluation ψ) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro v hv
  have h := negativeSpinorEvaluation_norm_sq ψ v
  rw [hv, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
  have hvn : ‖v‖ ^ 2 = 0 :=
    (mul_eq_zero.mp h.symm).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ))
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hvn)

/-- Universal connection variation reaches the whole opposite chiral fiber.
This uses real dimension four; it does not assert complex linearity in v. -/
theorem positiveSpinorEvaluation_bijective {ψ : positiveSpinors} (hψ : ψ ≠ 0) :
    Function.Bijective (positiveSpinorEvaluation ψ) := by
  exact ⟨positiveSpinorEvaluation_injective hψ,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) =
        Module.finrank ℝ negativeSpinors by simp [finrank_real_negativeSpinors])).mp
      (positiveSpinorEvaluation_injective hψ)⟩

theorem negativeSpinorEvaluation_bijective {ψ : negativeSpinors} (hψ : ψ ≠ 0) :
    Function.Bijective (negativeSpinorEvaluation ψ) := by
  exact ⟨negativeSpinorEvaluation_injective hψ,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) =
        Module.finrank ℝ positiveSpinors by simp [finrank_real_positiveSpinors])).mp
      (negativeSpinorEvaluation_injective hψ)⟩

/-- Actual real linear equivalence in the order required by universal
connection variation. -/
def positiveSpinorEvaluationEquiv (ψ : positiveSpinors) (hψ : ψ ≠ 0) :
    EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] negativeSpinors :=
  LinearEquiv.ofBijective (positiveSpinorEvaluation ψ)
    (positiveSpinorEvaluation_bijective hψ)

/-- The metric form of the evaluation result. -/
theorem positiveSpinorEvaluation_norm (ψ : positiveSpinors)
    (v : EuclideanSpace ℝ (Fin 4)) :
    ‖positiveSpinorEvaluation ψ v‖ = ‖v‖ * ‖ψ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [positiveSpinorEvaluation_norm_sq, mul_pow]

/-- The pointwise cokernel annihilator used in the universal Dirac argument.
The pairing is real, as the connection variations are real. -/
theorem eq_zero_of_pairing_positiveSpinorEvaluation {ψ : positiveSpinors}
    (hψ : ψ ≠ 0) (χ : negativeSpinors)
    (hχ : ∀ v : EuclideanSpace ℝ (Fin 4),
      Complex.re (inner ℂ (positiveSpinorEvaluation ψ v) χ) = 0) : χ = 0 := by
  obtain ⟨v, hv⟩ := (positiveSpinorEvaluation_bijective hψ).surjective χ
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) χ).trans (hv ▸ hχ v)

/-- If an imaginary determinant-connection change is i·v, the chiral
Dirac variation is (i/2)c(v), with the shared determinant convention. -/
def determinantVariationEvaluation (ψ : positiveSpinors) :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] negativeSpinors :=
  (Complex.I / 2 : ℂ) • positiveSpinorEvaluation ψ

@[simp] theorem determinantVariationEvaluation_coe (ψ : positiveSpinors)
    (v : EuclideanSpace ℝ (Fin 4)) :
    (determinantVariationEvaluation ψ v : SpinorFiber) =
      (Complex.I / 2 : ℂ) • fiberSymbol v ψ := rfl

/-- The actual nonzero half-determinant coefficient preserves the real
surjectivity required for perturbations; there is no lost factor-two image. -/
theorem determinantVariationEvaluation_bijective {ψ : positiveSpinors}
    (hψ : ψ ≠ 0) : Function.Bijective (determinantVariationEvaluation ψ) := by
  have hz : (Complex.I / 2 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero (by norm_num)
  exact (LinearEquiv.smulOfNeZero ℂ negativeSpinors (Complex.I / 2 : ℂ) hz).bijective.comp
    (positiveSpinorEvaluation_bijective hψ)

/-- Real cokernel orthogonality to every imaginary determinant-connection
variation forces the opposite-chirality spinor to vanish. -/
theorem eq_zero_of_pairing_determinantVariation {ψ : positiveSpinors}
    (hψ : ψ ≠ 0) (χ : negativeSpinors)
    (hχ : ∀ v : EuclideanSpace ℝ (Fin 4),
      Complex.re (inner ℂ (determinantVariationEvaluation ψ v) χ) = 0) : χ = 0 := by
  obtain ⟨v, hv⟩ := (determinantVariationEvaluation_bijective hψ).surjective χ
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) χ).trans (hv ▸ hχ v)

end
end IndexTheory.Index.Spin4
