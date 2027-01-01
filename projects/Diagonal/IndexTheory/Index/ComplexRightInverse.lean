import IndexTheory.Index.FiniteComplexStabilizer
import IndexTheory.Index.StabilizationTransition
import Mathlib.Tactic.Linter

/-! Construct a genuinely complex-linear right inverse from an actual real
right inverse of a complex-linear operator. This makes complex reference
stabilization transitions complex linear without assuming it of real data. -/
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.ComplexRightInverse
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The bounded complex-linear part, first on the original real carrier. -/
def complexPartReal (R : F →L[ℝ] E) : F →L[ℝ] E :=
  (2⁻¹ : ℝ) • (R - Complex.I • (R.comp (Complex.I • ContinuousLinearMap.id ℝ F)))

theorem complexPartReal_apply (R : F →L[ℝ] E) (y : F) :
    complexPartReal R y = (2⁻¹ : ℝ) • (R y - Complex.I • R (Complex.I • y)) := rfl

theorem complexPartReal_map_I (R : F →L[ℝ] E) (y : F) :
    complexPartReal R (Complex.I • y) = Complex.I • complexPartReal R y := by
  rw [complexPartReal_apply,complexPartReal_apply]
  rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,smul_neg,sub_neg_eq_add]
  rw [smul_comm Complex.I (2⁻¹ : ℝ),smul_sub,smul_smul,Complex.I_mul_I,neg_one_smul,sub_neg_eq_add]
  rw [add_comm]

/-- The complex scalar law is proved from the actual real-linear map and
its commutation with multiplication by i. -/
def of_commutes_I (L : F →L[ℝ] E) (hI : ∀ y, L (Complex.I • y) = Complex.I • L y) : F →L[ℂ] E where
  toFun := L
  map_add' := L.map_add
  map_smul' c y := by
    have hy : c • y = c.re • y + c.im • (Complex.I • y) := by
      calc
        c • y = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • y :=
          congrArg (fun z : ℂ => z • y) (Complex.re_add_im c).symm
        _ = _ := by rw [add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
    have hx : c • L y = c.re • L y + c.im • (Complex.I • L y) := by
      calc
        c • L y = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) • L y :=
          congrArg (fun z : ℂ => z • L y) (Complex.re_add_im c).symm
        _ = _ := by rw [add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
    rw [hy,map_add,map_smul,map_smul,hI,← hx]
    rfl
  cont := L.continuous

/-- A bounded complex-linear operator on the SAME original carriers. -/
def complexPart (R : F →L[ℝ] E) : F →L[ℂ] E :=
  of_commutes_I (complexPartReal R) (complexPartReal_map_I R)

theorem complexPart_apply (R : F →L[ℝ] E) (y : F) :
    complexPart R y = (2⁻¹ : ℝ) • (R y - Complex.I • R (Complex.I • y)) := rfl

/-- Taking the complex-linear part preserves the actual right-inverse
identity of a genuinely complex-linear operator. -/
theorem comp_complexPart (A : E →L[ℂ] F) (R : F →L[ℝ] E)
    (hR : (A.restrictScalars ℝ).comp R = ContinuousLinearMap.id ℝ F) :
    A.comp (complexPart R) = ContinuousLinearMap.id ℂ F := by
  have hr (y : F) : A (R y) = y := congrArg (fun T : F →L[ℝ] F => T y) hR
  ext y
  change A ((2⁻¹ : ℝ) • (R y - Complex.I • R (Complex.I • y))) = y
  rw [← Complex.coe_smul, map_smul, map_sub, map_smul, hr, hr,
    smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, Complex.coe_smul]
  rw [← two_smul ℝ y,smul_smul]
  norm_num


/-- Averaging depends continuously on the original bounded real inverse,
in the actual complex operator norm. -/
theorem continuous_complexPart : Continuous (complexPart (E := E) (F := F)) := by
  rw [(ContinuousLinearMap.isEmbedding_restrictScalars ℝ).continuous_iff]
  change Continuous (complexPartReal (E := E) (F := F))
  unfold complexPartReal
  fun_prop

/-- Already complex-linear splittings are unchanged by averaging. -/
theorem complexPart_restrict (R : F →L[ℂ] E) :
    complexPart (R.restrictScalars ℝ) = R := by
  ext y
  rw [complexPart_apply]
  change (2⁻¹ : ℝ) • (R y - Complex.I • R (Complex.I • y)) = R y
  rw [map_smul, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add,
    ← two_smul ℝ (R y), smul_smul]
  norm_num


section ActualFamily
variable {EC FC B : Type*} [NormedAddCommGroup EC] [NormedSpace ℂ EC]
  [NormedAddCommGroup FC] [NormedSpace ℂ FC]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The actual common complex stabilizer can be equipped with genuine complex
right inverses. Its stabilization enlargement kernels then have explicit
complex-linear splitting maps on the same ambient maxnorm product. -/
theorem exists_of_complex_affine_family
    (V : B →L[ℝ] (EC →L[ℂ] FC)) (D₀ : EC →L[ℂ] FC) (A : B → EC →L[ℂ] FC)
    (hA : ∀ b, A b = D₀ + V b) (hf : ∀ b, (A b).IsFredholm)
    (hE : CompleteSpace EC) (K : Set B) (hK : IsCompact K) :
    ∃ U : Submodule ℂ FC, FiniteDimensional ℂ U ∧
      ∀ b ∈ K,
        (∃ R : FC →L[ℂ] EC × U,
          (FiniteComplexStabilizer.complexAugmented U (A b)).comp R = ContinuousLinearMap.id ℂ FC ∧
          ∀ W : Submodule ℂ FC,
            ∃ e : ((FiniteComplexStabilizer.complexAugmented U (A b)).coprod W.subtypeL).ker
              ≃L[ℂ] (FiniteComplexStabilizer.complexAugmented U (A b)).ker × W,
              ∀ z, (e z).2 = z.val.2 ∧
                ((e z).1 : EC × U) = z.val.1 + R (W.subtypeL z.val.2)) ∧
        FiniteDimensional ℂ (FiniteComplexStabilizer.complexAugmented U (A b)).ker ∧
        (Module.finrank ℂ (FiniteComplexStabilizer.complexAugmented U (A b)).ker : ℤ) =
          (A b).toLinearMap.index + Module.finrank ℂ U := by
  obtain ⟨U,hU,hall⟩ := FiniteComplexStabilizer.exists_of_complex_affine_family
    V D₀ A hA hf hE K hK
  refine ⟨U,hU,?_⟩
  intro b hb
  obtain ⟨⟨R,hR⟩,hfin,hd⟩ := hall b hb
  have hr := comp_complexPart (FiniteComplexStabilizer.complexAugmented U (A b)) R hR
  refine ⟨⟨complexPart R,hr,?_⟩,hfin,hd⟩
  intro W
  refine ⟨StabilizationTransition.kernelEquiv
    (FiniteComplexStabilizer.complexAugmented U (A b)) (complexPart R) hr W.subtypeL,?_⟩
  intro z
  exact ⟨rfl,rfl⟩
end ActualFamily

end IndexTheory.Index.ComplexRightInverse
#lint- only unusedArguments simpNF synTaut
