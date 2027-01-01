import IndexTheory.Index.OrbitLinePullback
import Mathlib.LinearAlgebra.TensorProduct.Associator

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OrbitLineMultiplication
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine
open IndexTheory.Donaldson.ComplexHopfAtlas (circleCharacter)
open scoped TensorProduct
variable {X : Type*} [MulAction Circle X]

/-- Pointwise multiplication of the actual equivariant functions adds their
integer character weights. It does not replace either original fiber carrier. -/
def product (n m : ℤ) (q : QuotientBase (X := X))
    (s : Line n q) (t : Line m q) : Line (n+m) q where
  toFun x := s x*t x
  map_smul' z x := by
    rw [map_smulₛₗ,map_smulₛₗ]
    change ((z:ℂ)^n*s x)*((z:ℂ)^m*t x)=((z:ℂ)^(n+m))*(s x*t x)
    rw [zpow_add₀ z.coe_ne_zero]
    ring

@[simp] theorem product_apply (n m : ℤ) (q : QuotientBase (X := X))
    (s : Line n q) (t : Line m q) (x : Fiber q) : product n m q s t x=s x*t x := rfl

/-- Genuine complex bilinear multiplication on each original associated fiber. -/
def bilinear (n m : ℤ) (q : QuotientBase (X := X)) :
    Line n q →ₗ[ℂ] Line m q →ₗ[ℂ] Line (n+m) q where
  toFun s := {
    toFun := product n m q s
    map_add' := by intros; ext x; exact mul_add _ _ _
    map_smul' := by intro a t; ext x; change s x*(a*t x)=a*(s x*t x); ring }
  map_add' := by intros; ext t x; exact add_mul _ _ _
  map_smul' := by intro a s; ext t x; change (a*s x)*t x=a*(s x*t x); ring

/-- The tensor map is induced by genuine multiplication of functions. -/
def tensorMap (n m : ℤ) (q : QuotientBase (X := X)) :
    Line n q ⊗[ℂ] Line m q →ₗ[ℂ] Line (n+m) q := TensorProduct.lift (bilinear n m q)

@[simp] theorem tensorMap_tmul (n m : ℤ) (q : QuotientBase (X := X))
    (s : Line n q) (t : Line m q) : tensorMap n m q (s ⊗ₜ[ℂ] t)=product n m q s t := rfl

variable [IsCancelSMul Circle X]

/-- Every representative gives the SAME tensor map, with no chosen trivialization
in the result. The representative is only a proof of its invertibility. -/
theorem tensorMap_formula (n m : ℤ) (q : QuotientBase (X := X)) (x : Fiber q) :
    tensorMap n m q=
      (((TensorProduct.congr (evaluation n q x).toLinearEquiv (evaluation m q x).toLinearEquiv).trans
        (TensorProduct.lid ℂ ℂ)).trans (evaluation (n+m) q x).toLinearEquiv.symm).toLinearMap := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro s
  apply LinearMap.ext
  intro t
  apply (evaluation (n+m) q x).injective
  simp [tensorMap_tmul,TensorProduct.congr_tmul]

/-- Canonical tensor identification of the original weight-n and weight-m
fibers with weight n+m. This is a fiber theorem, not yet a tensor total-space
bundle construction or an integral Chern identity. -/
def tensorEquiv (n m : ℤ) (q : QuotientBase (X := X)) :
    Line n q ⊗[ℂ] Line m q ≃ₗ[ℂ] Line (n+m) q :=
  LinearEquiv.ofBijective (tensorMap n m q) (by
    rw [tensorMap_formula n m q ⟨q.out,Quotient.out_eq q⟩]
    exact LinearEquiv.bijective _)

@[simp] theorem tensorEquiv_tmul (n m : ℤ) (q : QuotientBase (X := X))
    (s : Line n q) (t : Line m q) : tensorEquiv n m q (s ⊗ₜ[ℂ] t)=product n m q s t := rfl

end IndexTheory.Index.OrbitLineMultiplication
#lint- only unusedArguments simpNF synTaut
