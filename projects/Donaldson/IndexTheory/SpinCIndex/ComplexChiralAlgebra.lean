import IndexTheory.SpinCIndex.ComplexBlockOneForm
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The pair of original chiral endomorphism algebras

The product algebra keeps the two original complex operators. A fixed genuine
splitting maps it into the full original endomorphism algebra, preserving
identity and ordered multiplication. The intermediate product norm is not
asserted to be the original full-space Hermitian norm.
-/

noncomputable section
namespace IndexTheory.SpinCIndex

section Block
variable {F P N : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedSpace ℝ P] [IsScalarTower ℝ ℂ P]
  [NormedAddCommGroup N] [NormedSpace ℂ N] [NormedSpace ℝ N] [IsScalarTower ℝ ℂ N]

/-- Embed the SAME chiral pair through the supplied original splitting. -/
def complexChiralBlock (e : F ≃L[ℂ] (P × N)) :
    ((P →L[ℂ] P) × (N →L[ℂ] N)) →L[ℝ] (F →L[ℂ] F) :=
  ((e.symm.arrowCongr e.symm).toContinuousLinearMap.comp
    (ContinuousLinearMap.prodMapL ℂ P P N N)).restrictScalars ℝ

/-- Every block value is exactly the original split, chiral actions and inverse. -/
theorem complexChiralBlock_apply (e : F ≃L[ℂ] (P × N))
    (A : (P →L[ℂ] P) × (N →L[ℂ] N)) (ξ : F) :
    complexChiralBlock e A ξ = e.symm (A.1 (e ξ).1, A.2 (e ξ).2) := rfl

/-- The product-algebra identity becomes the identity of the original full space. -/
theorem complexChiralBlock_one (e : F ≃L[ℂ] (P × N)) :
    complexChiralBlock e 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro ξ
  change e.symm ((1 : P →L[ℂ] P) (e ξ).1, (1 : N →L[ℂ] N) (e ξ).2) = ξ
  simp only [one_apply_eq_self, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]

/-- Ordered multiplication agrees with composition on the SAME full space. -/
theorem complexChiralBlock_mul (e : F ≃L[ℂ] (P × N))
    (A B : (P →L[ℂ] P) × (N →L[ℂ] N)) :
    complexChiralBlock e (A * B) = complexChiralBlock e A * complexChiralBlock e B := by
  apply ContinuousLinearMap.ext
  intro ξ
  simp only [mul_apply_eq_comp, complexChiralBlock_apply, ContinuousLinearEquiv.apply_symm_apply,
    Prod.fst_mul, Prod.snd_mul]

/-- The existing one-form assembly is pointwise this SAME algebra embedding. -/
theorem complexBlockOneForm_eq_complexChiralBlock
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (e : F ≃L[ℂ] (P × N))
    (a : D →L[ℝ] (P →L[ℂ] P)) (b : D →L[ℝ] (N →L[ℂ] N)) (v : D) :
    complexBlockOneForm e (a, b) v = complexChiralBlock e (a v, b v) := rfl
end Block

section Trace
variable {P N : Type*}
  [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup N] [NormedSpace ℂ N] [FiniteDimensional ℂ N]

/-- Real part of the difference of the SAME complex chiral traces. -/
def chiralRealTrace : ((P →L[ℂ] P) × (N →L[ℂ] N)) →L[ℝ] ℝ :=
  Complex.reCLM.comp
    ((((LinearMap.trace ℂ P).comp (ContinuousLinearMap.coeLM ℂ)).coprod
      (-((LinearMap.trace ℂ N).comp (ContinuousLinearMap.coeLM ℂ)))).toContinuousLinearMap.restrictScalars ℝ)

/-- No realification or dimension factor is inserted in this trace. -/
theorem chiralRealTrace_apply (A : (P →L[ℂ] P) × (N →L[ℂ] N)) :
    chiralRealTrace A =
      (LinearMap.trace ℂ P A.1.toLinearMap - LinearMap.trace ℂ N A.2.toLinearMap).re := rfl

/-- Equal complex chiral ranks give zero trace of the identity. -/
theorem chiralRealTrace_one (h : Module.finrank ℂ P = Module.finrank ℂ N) :
    chiralRealTrace (1 : (P →L[ℂ] P) × (N →L[ℂ] N)) = 0 := by
  rw [chiralRealTrace_apply]
  change (LinearMap.trace ℂ P 1 - LinearMap.trace ℂ N 1).re = 0
  simp only [LinearMap.trace_one, h, sub_self, Complex.zero_re]

/-- The chiral trace kills commutators in the actual product algebra. -/
theorem chiralRealTrace_commutator (A B : (P →L[ℂ] P) × (N →L[ℂ] N)) :
    chiralRealTrace (A * B - B * A) = 0 := by
  rw [chiralRealTrace_apply]
  change (LinearMap.trace ℂ P (A.1.toLinearMap * B.1.toLinearMap - B.1.toLinearMap * A.1.toLinearMap) -
    LinearMap.trace ℂ N (A.2.toLinearMap * B.2.toLinearMap - B.2.toLinearMap * A.2.toLinearMap)).re = 0
  simp only [map_sub, LinearMap.trace_mul_comm ℂ A.1.toLinearMap B.1.toLinearMap,
    LinearMap.trace_mul_comm ℂ A.2.toLinearMap B.2.toLinearMap, sub_self, Complex.zero_re]
end Trace

end IndexTheory.SpinCIndex
