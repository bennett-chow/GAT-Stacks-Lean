import IndexTheory.Donaldson.IntersectionForm
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
Checked specification of a candidate real carrier for the signature of the
original integral intersection pairing. This is an Air consumer/prototype,
not a claimed Pro export. Finite dimensionality, symmetry and the canonical
comparison with smooth real cohomology remain geometric producer obligations.
-/

noncomputable section
open DifferentialGeometry.Topology TensorProduct
open scoped TensorProduct

namespace IndexTheory.SpinCIndex.ProSignatureCarrierConsumer

variable {M : Type*} [TopologicalSpace M]

/-- Scalar extension retains the original integral cohomology as its input. -/
abbrev RealH2 (M : Type*) [TopologicalSpace M] :=
  ℝ ⊗[ℤ] Donaldson.IntegralH2 M

/-- Base change of the actual double-cap/augmentation pairing on supplied u. -/
def realIntersection (u : integralSingularHomology 4 M) : LinearMap.BilinForm ℝ (RealH2 M) :=
  (Donaldson.intersectionForm u).baseChange ℝ

/-- An integer-valued candidate signature, meaningful geometrically only after
finite-dimensionality and symmetry of the actual carrier are established. -/
def integralSignature (u : integralSingularHomology 4 M) : ℤ :=
  (sigPos (realIntersection u).toQuadraticMap : ℤ) -
    (sigNeg (realIntersection u).toQuadraticMap : ℤ)

/-- The real pairing on canonical images is exactly the original integer pairing. -/
theorem realIntersection_tmul (u : integralSingularHomology 4 M)
    (a b : ℝ) (x y : Donaldson.IntegralH2 M) :
    realIntersection u (a ⊗ₜ[ℤ] x) (b ⊗ₜ[ℤ] y) =
      (Donaldson.intersectionForm u x y : ℝ) * a * b := by
  rw [realIntersection, LinearMap.BilinForm.baseChange_tmul]
  simp only [zsmul_eq_mul]
  ring

/-- Reversing the supplied fundamental class negates the same real pairing. -/
theorem realIntersection_neg (u : integralSingularHomology 4 M) :
    realIntersection (-u) = -realIntersection u := by
  ext x y
  simp [realIntersection, Donaldson.intersectionForm_neg]


/-- The candidate signature has the required sign under orientation reversal. -/
theorem integralSignature_neg (u : integralSingularHomology 4 M) :
    integralSignature (-u) = -integralSignature u := by
  rw [integralSignature, realIntersection_neg, LinearMap.BilinMap.toQuadraticMap_neg]
  simp only [sigPos_neg, sigNeg_neg, integralSignature]
  ring

#check @realIntersection_tmul
#check @realIntersection_neg
#check @integralSignature_neg
#print axioms realIntersection
#print axioms integralSignature
#print axioms realIntersection_tmul
#print axioms realIntersection_neg
#print axioms integralSignature_neg

end IndexTheory.SpinCIndex.ProSignatureCarrierConsumer
