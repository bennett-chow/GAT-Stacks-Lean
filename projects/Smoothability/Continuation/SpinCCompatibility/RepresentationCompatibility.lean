import Smoothability.LinearAlgebra.PositiveSpinRepresentation
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Neg
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Map
import Continuation.SpinCCompatibility.Donor.SpinCGroup4

/-! # The genuine quotient map from the accepted Spin representation to SpinC -/

noncomputable section
open scoped Matrix
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility


local notation "Q" => TauCeti.realCliffordForm 4 0
local notation "N" => IndexTheory.Index.negativeMetricQuadraticForm
  (EuclideanSpace ℝ (Fin 4))

/-- The positive algebraic symbol is exactly `i` times the donor symbol. -/
theorem positive_symbol_eq (v : Fin 4 → ℝ) :
    PositiveCliffordQuaternionic.symbol v =
      Complex.I • Spin4.symbol (WithLp.toLp 2 v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [PositiveCliffordQuaternionic.symbol, Spin4.symbol, Spin4.symbolComplex,
      Spin4.clifford,
      Fin.sum_univ_succ] <;>
    ring_nf <;> simp [Complex.I_sq]

/-- The accepted native Dirac factor removes that phase exactly. -/
theorem native_clifford_eq (v : Fin 4 → ℝ) :
    (-Complex.I) • PositiveCliffordQuaternionic.symbol v = Spin4.symbol (WithLp.toLp 2 v) := by
  rw [positive_symbol_eq, smul_smul]
  have h : (-Complex.I) * Complex.I = 1 := by simp
  rw [h, one_smul]

/-- The positive and negative sectors have the same sign and coordinate order. -/
theorem chirality_eq : PositiveCliffordQuaternionic.chirality =
      Spin4.chirality := by
  rw [Spin4.chirality_eq]
  rfl

/-- Negating the actual coordinate quadratic form gives the donor Euclidean form. -/
def negativeCoordinateIsometry : (-Q).IsometryEquiv N where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm
  map_app' v := by
    have hQ : Q v = ∑ i : Fin 4, v i * v i := by
      rw [TauCeti.realCliffordForm_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [TauCeti.realCliffordWeight_of_lt i.isLt, one_mul]
    change N (WithLp.toLp 2 v) = -Q v
    rw [IndexTheory.Index.negativeMetricQuadraticForm_apply, hQ,
      EuclideanSpace.real_norm_sq_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [pow_two]

/-- The actual Spin isomorphism, with the even-product sign built in. -/
def donorSpinEquiv : spinGroup Q ≃* Spin4.CliffordSpin4 :=
  (CliffordAlgebra.spinGroupEquivNeg Q).trans negativeCoordinateIsometry.spinGroupEquiv

/-- Equality on paired vectors determines equality of the even representations. -/
theorem even_representation_eq (a : CliffordAlgebra.even Q) :
    Spin4.representation
      (CliffordAlgebra.map negativeCoordinateIsometry.toIsometry
        (CliffordAlgebra.evenEquivEvenNeg Q a)) =
      PositiveCliffordQuaternionic.representation a := by
  let f : CliffordAlgebra.even Q →ₐ[ℝ] Spin4.SpinMatrix :=
    ((Spin4.representation.comp
      (CliffordAlgebra.map negativeCoordinateIsometry.toIsometry)).comp
        (CliffordAlgebra.even (-Q)).val).comp
          (CliffordAlgebra.evenEquivEvenNeg Q).toAlgHom
  let g : CliffordAlgebra.even Q →ₐ[ℝ] Spin4.SpinMatrix :=
    PositiveCliffordQuaternionic.representation.comp (CliffordAlgebra.even Q).val
  have h : f = g := by
    apply CliffordAlgebra.even.algHom_ext
    apply CliffordAlgebra.EvenHom.ext
    apply LinearMap.ext₂
    intro v w
    change Spin4.representation
      (CliffordAlgebra.map negativeCoordinateIsometry.toIsometry
        (CliffordAlgebra.evenEquivEvenNeg Q
          ((CliffordAlgebra.even.ι Q).bilin v w))) =
      PositiveCliffordQuaternionic.representation
        (CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q w)
    rw [CliffordAlgebra.evenEquivEvenNeg_apply, CliffordAlgebra.evenToNeg_ι]
    simp only [NegMemClass.coe_neg, CliffordAlgebra.coe_even_ι_bilin,
      map_neg, map_mul, CliffordAlgebra.map_apply_ι,
      PositiveCliffordQuaternionic.representation_ι]
    change -(Spin4.representation (IndexTheory.Index.cliffordSymbol (WithLp.toLp 2 v)) *
      Spin4.representation (IndexTheory.Index.cliffordSymbol (WithLp.toLp 2 w))) =
      PositiveCliffordQuaternionic.symbol v * PositiveCliffordQuaternionic.symbol w
    rw [Spin4.representation_symbol, Spin4.representation_symbol,
      positive_symbol_eq, positive_symbol_eq, smul_mul_smul_comm]
    simp
  exact DFunLike.congr_fun h a

/-- The original Spin transition matrix agrees literally after actual group transport. -/
theorem spin_representation_eq (s : spinGroup Q) :
    (Spin4.spinMatrixRepresentation (donorSpinEquiv s) : Spin4.SpinMatrix) =
      PositiveCliffordQuaternionic.spinRepresentation s := by
  change Spin4.representation (donorSpinEquiv s : Spin4.RealClifford4) =
      PositiveCliffordQuaternionic.representation s
  simp only [donorSpinEquiv, MulEquiv.trans_apply,
    QuadraticMap.IsometryEquiv.spinGroupEquiv_apply,
    QuadraticMap.Isometry.coe_spinGroupMap_apply,
    CliffordAlgebra.coe_spinGroupEquivNeg_apply]
  exact even_representation_eq (CliffordAlgebra.spinGroupToEven Q s)

/-- The source Spin group maps to the genuine donor central quotient at circle value one. -/
def spinToSpinC : spinGroup Q →* Spin4.CliffordSpinC4 :=
  (QuotientGroup.mk' Spin4.spinCDiagonal).comp
    (donorSpinEquiv.toMonoidHom.prod (1 : spinGroup Q →* Circle))

/-- No central phase remains in the donor spinor action. -/
theorem spinC_representation_eq (s : spinGroup Q) :
    (Spin4.spinCMatrixRepresentation (spinToSpinC s) : Spin4.SpinMatrix) =
      PositiveCliffordQuaternionic.spinRepresentation s := by
  change (Spin4.spinCMatrixRepresentation
    (QuotientGroup.mk (donorSpinEquiv s, (1 : Circle))) : Spin4.SpinMatrix) = _
  rw [Spin4.spinCMatrixRepresentation_mk]
  simpa using spin_representation_eq s

/-- The actual quotient determinant character is trivial on the source Spin group. -/
theorem spinToSpinC_determinant (s : spinGroup Q) :
    Spin4.spinCDeterminant (spinToSpinC s) = 1 := by
  change Spin4.spinCDeterminant
    (QuotientGroup.mk (donorSpinEquiv s, (1 : Circle))) = 1
  rw [Spin4.spinCDeterminant_mk]
  simp

end Smoothability.SpinSpinCCompatibility
