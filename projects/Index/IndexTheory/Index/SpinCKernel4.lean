import IndexTheory.Index.SpinCCliffordFaithfulness4
import IndexTheory.Index.SpinCTransition4
import IndexTheory.Index.SpinCCover4

/-!
# Exact algebraic kernels of spin and spin-c tangent representations

Faithfulness of the actual Clifford representation, together with its scalar
commutant and chiral determinant, determines the genuine tangent kernels.
These results assert algebraic exactness; smooth covering and smooth local
lifting statements remain separate obligations.
-/

namespace IndexTheory.Index.Spin4
noncomputable section
open scoped Matrix ComplexConjugate

/-- The genuine spin representation is faithful. -/
theorem spinMatrixRepresentation_injective : Function.Injective spinMatrixRepresentation := by
  intro s t h
  apply Subtype.ext
  apply representation_injective
  exact congrArg (fun U : unitary SpinMatrix => (U : SpinMatrix)) h

/-- The two scalar spin elements are distinct. -/
theorem spinNegOne_ne_one : spinNegOne ≠ 1 := by
  intro h
  have hm := congrArg (fun s : CliffordSpin4 => (spinMatrixRepresentation s : SpinMatrix) 0 0) h
  norm_num at hm

/-- The canonical spin tangent action has exactly the two scalar elements in
its kernel. This does not assert the topology of a double covering. -/
theorem spinTangentIsometry_eq_one_iff (s : CliffordSpin4) :
    spinTangentIsometry s = 1 ↔ s = 1 ∨ s = spinNegOne := by
  constructor
  · intro hs
    let U : SpinMatrix := spinMatrixRepresentation s
    have hcomm (i : Fin 4) : U * clifford i = clifford i * U := by
      have h := spinMatrixRepresentation_covariance s (EuclideanSpace.single i 1)
      rw [hs] at h
      change U * symbol (EuclideanSpace.single i 1) = symbol (EuclideanSpace.single i 1) * U at h
      simpa only [← representation_basis, representation_symbol] using h
    have hscalar := clifford_commutant_scalar U hcomm
    have hd := (spinMatrixRepresentation_chiral_det s).1
    change (positiveMatrix U).det = 1 at hd
    rw [hscalar] at hd
    have hu : (U 0 0) ^ 2 = 1 := by
      simpa [positiveMatrix, Matrix.det_fin_two, Matrix.submatrix, Matrix.one_apply, pow_two] using hd
    rcases sq_eq_one_iff.mp hu with h | h
    · left
      apply spinMatrixRepresentation_injective
      apply Subtype.ext
      simpa [U, h] using hscalar
    · right
      apply spinMatrixRepresentation_injective
      apply Subtype.ext
      simpa [U, h] using hscalar
  · rintro (rfl | rfl) <;> simp

/-- The central circle in the actual spin-c quotient is embedded faithfully. -/
theorem spinCCentralCircle_injective : Function.Injective spinCCentralCircle := by
  intro z w h
  have hm := congrArg (fun g =>
    (spinCMatrixRepresentation g : SpinMatrix) 0 0) h
  simp only [spinCCentralCircle_matrix, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at hm
  exact Subtype.ext hm

private theorem spinC_negative_representative (z : Circle) :
    (QuotientGroup.mk (spinNegOne, z) : CliffordSpinC4) = spinCCentralCircle (-z) := by
  have hd : (QuotientGroup.mk spinCDiagonalSign : CliffordSpinC4) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Or.inr rfl)
  have hp : (spinNegOne, z) = spinCDiagonalSign * ((1 : CliffordSpin4), -z) := by
    ext <;> simp [spinCDiagonalSign]
  rw [hp, QuotientGroup.mk_mul, hd, one_mul]
  rfl

/-- The canonical spin-c tangent kernel is exactly the genuine central circle. -/
theorem spinCTangentIsometry_eq_one_iff (g : CliffordSpinC4) :
    spinCTangentIsometry g = 1 ↔ ∃ z : Circle, spinCCentralCircle z = g := by
  constructor
  · induction g using Quotient.inductionOn' with
    | h p =>
      obtain ⟨s, z⟩ := p
      simp only [spinCTangentIsometry_mk]
      intro hs
      rcases (spinTangentIsometry_eq_one_iff s).mp hs with rfl | rfl
      · exact ⟨z, rfl⟩
      · exact ⟨-z, (spinC_negative_representative z).symm⟩
  · rintro ⟨z, rfl⟩
    exact spinCCentralCircle_tangent z

/-- Exactness of the genuine central-circle and tangent homomorphisms. -/
theorem spinCTangentIsometry_ker :
    spinCTangentIsometry.ker = spinCCentralCircle.range := by
  ext g
  exact spinCTangentIsometry_eq_one_iff g

/-- The genuine spin-c quotient acts faithfully on the actual full spinor fiber. -/
theorem spinCMatrixRepresentation_injective : Function.Injective spinCMatrixRepresentation := by
  apply (injective_iff_map_eq_one spinCMatrixRepresentation).mpr
  intro g hg
  have hmat : (spinCMatrixRepresentation g : SpinMatrix) = 1 :=
    congrArg (fun U : unitary SpinMatrix => (U : SpinMatrix)) hg
  have hR : spinCTangentIsometry g = 1 := by
    apply LinearIsometryEquiv.ext
    intro v
    apply symbol_injective
    have h := spinCMatrixRepresentation_covariance g v
    rw [hmat, one_mul, mul_one] at h
    exact h.symm
  obtain ⟨z, rfl⟩ := (spinCTangentIsometry_eq_one_iff g).mp hR
  have hz := congrArg (fun A : SpinMatrix => A 0 0) hmat
  simp only [spinCCentralCircle_matrix, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at hz
  have heq : z = 1 := Subtype.ext hz
  simp [heq]

/-- Every fiber of the actual spin tangent map is the expected two-point set. -/
theorem spinTangentIsometry_eq_iff (s t : CliffordSpin4) :
    spinTangentIsometry s = spinTangentIsometry t ↔ s = t ∨ s = spinNegOne * t := by
  have hm : spinTangentIsometry s = spinTangentIsometry t ↔
      spinTangentIsometry (s * t⁻¹) = 1 := by simp [mul_inv_eq_one]
  rw [hm, spinTangentIsometry_eq_one_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (mul_inv_eq_one.mp h)
    · right
      have hh := congrArg (fun u : CliffordSpin4 => u * t) h
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using hh
  · rintro (rfl | rfl)
    · simp
    · right
      simp only [mul_assoc, mul_inv_cancel, mul_one]

/-- Every spin-c tangent fiber is a torsor for the actual embedded central circle,
stated as existence of a central multiplier. -/
theorem spinCTangentIsometry_eq_iff (g h : CliffordSpinC4) :
    spinCTangentIsometry g = spinCTangentIsometry h ↔
      ∃ z : Circle, g = spinCCentralCircle z * h := by
  have hm : spinCTangentIsometry g = spinCTangentIsometry h ↔
      spinCTangentIsometry (g * h⁻¹) = 1 := by simp [mul_inv_eq_one]
  rw [hm, spinCTangentIsometry_eq_one_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hh := congrArg (fun u : CliffordSpinC4 => u * h) hz
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hh.symm
  · rintro ⟨z, rfl⟩
    exact ⟨z, by simp only [mul_assoc, mul_inv_cancel, mul_one]⟩

end
end IndexTheory.Index.Spin4
