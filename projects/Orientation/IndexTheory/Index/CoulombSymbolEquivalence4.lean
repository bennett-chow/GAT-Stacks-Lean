import IndexTheory.Index.CoulombPrincipalSymbol4
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.CoulombSymbolEquivalence4
open MetricComplexTwoForm4 MetricTwoFormRange4 MetricSelfDualProjection4 CoulombPrincipalSymbol4
open scoped Matrix RealInnerProductSpace

private def encode (v : Fin 3 → ℝ) : C6 :=
  WithLp.toLp 2 ![Complex.I * (v 0 : ℂ), Complex.I * (v 1 : ℂ),
    Complex.I * (v 2 : ℂ), Complex.I * (v 2 : ℂ),
    -(Complex.I * (v 1 : ℂ)), Complex.I * (v 0 : ℂ)]

private theorem encode_mem (v : Fin 3 → ℝ) : encode v ∈ imaginarySelfDual := by
  rw [mem_imaginarySelfDual]
  constructor
  · intro p
    fin_cases p <;> simp [encode]
  · ext p
    fin_cases p <;> simp [encode,starOperator_apply]

/-- Concrete coordinate equivalence proves the dimension of the actual target.
It does not change that target's inherited norm. -/
def imaginarySelfDualCoordinates : imaginarySelfDual ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun z := ![(z.val 0).im,(z.val 1).im,(z.val 2).im]
  invFun v := ⟨encode v,encode_mem v⟩
  left_inv z := by
    apply Subtype.ext
    obtain ⟨hi,hs⟩ := (mem_imaginarySelfDual z.val).mp z.property
    have hre (p : Fin 6) : (z.val p).re = 0 := by
      have h := congrArg Complex.re (hi p)
      simp only [Complex.star_def,Complex.conj_re,Complex.neg_re] at h
      linarith
    have h5 : z.val 5 = z.val 0 := by
      simpa [starOperator_apply] using congrArg (fun w : C6 => w 0) hs
    have h4 : z.val 4 = -z.val 1 := by
      have h := congrArg (fun w : C6 => w 1) hs
      simpa [starOperator_apply] using congrArg Neg.neg h
    have h3 : z.val 3 = z.val 2 := by
      simpa [starOperator_apply] using congrArg (fun w : C6 => w 2) hs
    ext p
    fin_cases p <;> apply Complex.ext <;> simp [encode,hre,h3,h4,h5]
  right_inv v := by
    ext p
    fin_cases p <;> simp [encode]
  map_add' z w := by ext p; fin_cases p <;> simp
  map_smul' r z := by ext p; fin_cases p <;> simp [Complex.real_smul]

theorem imaginarySelfDual_finrank : Module.finrank ℝ imaginarySelfDual = 3 := by
  rw [imaginarySelfDualCoordinates.finrank_eq]
  simp

/-- SAME scalar/positive-star symbol, restricted to its actual closed target. -/
def symbol (ξ : R4) : R4 →L[ℝ] (ℝ × imaginarySelfDual) :=
  (-innerSL ℝ ξ).prod ((plusSymbolLinear ξ).codRestrict imaginarySelfDual (plusSymbol_mem ξ))

theorem symbol_apply (ξ a : R4) :
    symbol ξ a = (-inner ℝ ξ a,⟨plusSymbol ξ a,plusSymbol_mem ξ a⟩) := rfl

theorem symbol_injective (ξ : R4) (hξ : ξ ≠ 0) : Function.Injective (symbol ξ) := by
  intro a b h
  apply coulombSymbol_injective ξ hξ
  exact congrArg (fun z : ℝ × imaginarySelfDual => (z.1,(z.2 : C6))) h

/-- Genuine continuous linear equivalence for every nonzero real frequency. -/
def symbolEquiv (ξ : R4) (hξ : ξ ≠ 0) : R4 ≃L[ℝ] (ℝ × imaginarySelfDual) :=
  (LinearEquiv.ofInjectiveOfFinrankEq (symbol ξ).toLinearMap (symbol_injective ξ hξ)
    (by simp [Module.finrank_prod,imaginarySelfDual_finrank])).toContinuousLinearEquiv

theorem symbolEquiv_apply (ξ : R4) (hξ : ξ ≠ 0) (a : R4) :
    symbolEquiv ξ hξ a = symbol ξ a := rfl

theorem symbol_surjective (ξ : R4) (hξ : ξ ≠ 0) : Function.Surjective (symbol ξ) :=
  (symbolEquiv ξ hξ).surjective

theorem inverse_symbol (ξ : R4) (hξ : ξ ≠ 0) (y : ℝ × imaginarySelfDual) :
    symbol ξ ((symbolEquiv ξ hξ).symm y) = y :=
  (symbolEquiv ξ hξ).apply_symm_apply y

/-- An inverse bound in the unchanged default product / inherited C6 norm. -/
theorem inverse_norm_le (ξ : R4) (hξ : ξ ≠ 0) (y : ℝ × imaginarySelfDual) :
    ‖(symbolEquiv ξ hξ).symm y‖ ≤ (2 / ‖ξ‖) * ‖y‖ := by
  let a := (symbolEquiv ξ hξ).symm y
  have hy := inverse_symbol ξ hξ y
  have hfirst : -inner ℝ ξ a = y.1 := congrArg Prod.fst hy
  have hsecond : plusSymbol ξ a = (y.2 : C6) :=
    congrArg (fun z : ℝ × imaginarySelfDual => (z.2 : C6)) hy
  have hid := symbol_norm_sq ξ a
  have hi : |inner ℝ ξ a| = ‖y.1‖ := by rw [← hfirst,Real.norm_eq_abs,abs_neg]
  rw [hi,hsecond] at hid
  have hf : ‖y.1‖ ≤ ‖y‖ := norm_fst_le y
  have hs : ‖(y.2 : C6)‖ ≤ ‖y‖ := norm_snd_le y
  have hf2 : ‖y.1‖ ^ 2 ≤ ‖y‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hf
  have hs2 : ‖(y.2 : C6)‖ ^ 2 ≤ ‖y‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hs
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hmul : ‖ξ‖ * ‖a‖ ≤ 2 * ‖y‖ := by
    nlinarith [mul_nonneg (norm_nonneg ξ) (norm_nonneg a),norm_nonneg y]
  change ‖a‖ ≤ _
  have hdiv : ‖a‖ ≤ (2 * ‖y‖) / ‖ξ‖ :=
    (le_div_iff₀ hn).mpr (by simpa [mul_comm] using hmul)
  simpa [div_mul_eq_mul_div] using hdiv

theorem inverse_opNorm_le (ξ : R4) (hξ : ξ ≠ 0) :
    ‖(symbolEquiv ξ hξ).symm.toContinuousLinearMap‖ ≤ 2 / ‖ξ‖ := by
  exact (symbolEquiv ξ hξ).symm.toContinuousLinearMap.opNorm_le_bound
    (by positivity) (inverse_norm_le ξ hξ)

section Geometry
open Bundle DifferentialGeometry Spin4
open scoped Manifold ContDiff
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M) (x : M) (p : MetricTangentCoframe g x)

/-- Actual original continuous covector reconstructed from metric coordinates. -/
def covectorFromCoordinates (v : R4) : TangentSpace I x →L[ℝ] ℝ :=
  (innerSL ℝ v).comp (p.toContinuousLinearEquiv g).toContinuousLinearMap

theorem covectorCoordinates_fromCoordinates (v : R4) :
    covectorCoordinates g x p (covectorFromCoordinates g x p v) = v := by
  ext i
  rw [covectorCoordinates_apply]
  change inner ℝ v ((p.toContinuousLinearEquiv g)
    ((p.toContinuousLinearEquiv g).symm (EuclideanSpace.single i 1))) = v i
  rw [ContinuousLinearEquiv.apply_symm_apply]
  simp [EuclideanSpace.inner_single_right]

/-- Every actual scalar/imaginary-selfdual output has a unique original covector
preimage, with the same metric coordinate inverse bound. -/
theorem geometric_inverse_exists
    (ξ : TangentSpace I x →L[ℝ] ℝ) (hξ : ξ ≠ 0)
    (s : ℝ) (z : imaginarySelfDual) :
    ∃ a : TangentSpace I x →L[ℝ] ℝ,
      -ξ (metricCovectorSharp g x a) = s ∧
      projection (tangentCoordinatesEquiv g x p (imaginaryWedgeForm ξ a)) = (z : C6) ∧
      ‖covectorCoordinates g x p a‖ ≤
        (2 / ‖covectorCoordinates g x p ξ‖) * ‖(s,z)‖ ∧
      ∀ b : TangentSpace I x →L[ℝ] ℝ,
        -ξ (metricCovectorSharp g x b) = s →
        projection (tangentCoordinatesEquiv g x p (imaginaryWedgeForm ξ b)) = (z : C6) → b = a := by
  have hn : covectorCoordinates g x p ξ ≠ 0 := by
    intro h
    exact hξ (covectorCoordinates_injective g x p
      (h.trans (covectorCoordinates_zero g x p).symm))
  let v := (symbolEquiv (covectorCoordinates g x p ξ) hn).symm (s,z)
  let a := covectorFromCoordinates g x p v
  have ha : covectorCoordinates g x p a = v := covectorCoordinates_fromCoordinates g x p v
  have he := inverse_symbol (covectorCoordinates g x p ξ) hn (s,z)
  have hi : -ξ (metricCovectorSharp g x a) = s := by
    have h := congrArg Prod.fst he
    change -inner ℝ (covectorCoordinates g x p ξ) v = s at h
    rw [← ha,covectorCoordinates_inner] at h
    exact h
  have hp : projection (tangentCoordinatesEquiv g x p (imaginaryWedgeForm ξ a)) = (z : C6) := by
    have h := congrArg (fun y : ℝ × imaginarySelfDual => (y.2 : C6)) he
    change plusSymbol (covectorCoordinates g x p ξ) v = (z : C6) at h
    rw [← ha] at h
    exact (congrArg projection (tangentCoordinates_imaginaryWedge g x p ξ a)).trans h
  refine ⟨a,hi,hp,?_,?_⟩
  · rw [ha]
    exact inverse_norm_le (covectorCoordinates g x p ξ) hn (s,z)
  · intro b hb hbp
    apply geometric_symbol_injective g x p ξ hξ
    exact Prod.ext (hb.trans hi.symm) (hbp.trans hp.symm)

end Geometry

end IndexTheory.Index.CoulombSymbolEquivalence4
#lint- only unusedArguments simpNF synTaut
