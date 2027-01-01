import Continuation.SpinCCompatibility.Donor.SpinorFibers4
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.Analysis.Complex.Circle
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center

/-!
# The genuine Clifford spin group and its four-dimensional spin representation

The group in this file is mathlib's `spinGroup` of the negative Euclidean
quadratic form. Its action is obtained from the existing Clifford-algebra
representation, not specified by an assumed intertwining law. The algebraic
spin-c central quotient is built from this group and the unit circle.

The covering map onto positive frames, smooth local lifts and existence of
spin-c structures on manifolds are separate geometric obligations.
-/

namespace IndexTheory.Index.Spin4

noncomputable section
open scoped Matrix ComplexConjugate

/-- The real Clifford algebra of the existing Euclidean model. -/
abbrev RealClifford4 :=
  CliffordAlgebra (negativeMetricQuadraticForm (EuclideanSpace ℝ (Fin 4)))

/-- The genuine spin group supplied by the pinned Clifford-algebra library. -/
abbrev CliffordSpin4 :=
  spinGroup (negativeMetricQuadraticForm (EuclideanSpace ℝ (Fin 4)))

/-- The matrix representation respects Clifford conjugation and the Hermitian adjoint. -/
theorem representation_star (a : RealClifford4) :
    representation (star a) = (representation a)ᴴ := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r =>
    simp only [CliffordAlgebra.star_algebraMap, AlgHom.commutes]
    simp [Algebra.algebraMap_eq_smul_one]
  | ι v =>
    change representation (star (cliffordSymbol v)) = (representation (cliffordSymbol v))ᴴ
    rw [cliffordSymbol, CliffordAlgebra.star_ι, map_neg]
    change -representation (cliffordSymbol v) = (representation (cliffordSymbol v))ᴴ
    rw [representation_symbol, symbol_conjTranspose]
  | mul a b ha hb => simp [star_mul, ha, hb, Matrix.conjTranspose_mul]
  | add a b ha hb => simp [star_add, ha, hb]

/-- All even Clifford elements preserve the fixed chirality. -/
theorem representation_even_chirality (a : RealClifford4)
    (ha : a ∈ CliffordAlgebra.even
      (negativeMetricQuadraticForm (EuclideanSpace ℝ (Fin 4)))) :
    chirality * representation a = representation a * chirality := by
  have hsymbol (v : EuclideanSpace ℝ (Fin 4)) :
      chirality * symbol v = -(symbol v * chirality) := by
    simp [symbol, symbolComplex, Finset.mul_sum, Finset.sum_mul,
      chirality_anticomm, Finset.sum_neg_distrib]
  induction a, ha using CliffordAlgebra.even_induction with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add a b ha hb hca hcb => simp [mul_add, add_mul, hca, hcb]
  | ι_mul_ι_mul v w a ha hca =>
    change chirality * representation (cliffordSymbol v * cliffordSymbol w * a) =
      representation (cliffordSymbol v * cliffordSymbol w * a) * chirality
    simp only [map_mul, representation_symbol]
    calc
      _ = -(symbol v * chirality) * symbol w * representation a := by
        rw [← mul_assoc, ← mul_assoc, hsymbol]
      _ = symbol v * symbol w * (chirality * representation a) := by
        rw [neg_mul, mul_assoc (symbol v), hsymbol, mul_neg, neg_neg]
        simp only [mul_assoc]
      _ = _ := by rw [hca]; simp only [mul_assoc]

/-- The genuine spin action as a group homomorphism to unitary matrices. -/
def spinMatrixRepresentation : CliffordSpin4 →* unitary SpinMatrix where
  toFun s := ⟨representation (s : RealClifford4), by
    constructor
    · change (representation (s : RealClifford4))ᴴ * representation (s : RealClifford4) = 1
      rw [← representation_star, ← map_mul, spinGroup.star_mul_self_of_mem s.property, map_one]
    · change representation (s : RealClifford4) * (representation (s : RealClifford4))ᴴ = 1
      rw [← representation_star, ← map_mul, spinGroup.mul_star_self_of_mem s.property, map_one]⟩
  map_one' := Subtype.ext (map_one representation)
  map_mul' a b := Subtype.ext (map_mul representation (a : RealClifford4) (b : RealClifford4))

/-- Spin transformations preserve the chirality attached to the reference orientation. -/
theorem spinMatrixRepresentation_chirality (s : CliffordSpin4) :
    chirality * (spinMatrixRepresentation s : SpinMatrix) =
      (spinMatrixRepresentation s : SpinMatrix) * chirality :=
  representation_even_chirality _ s.property.2


/-- Faithfulness on tangent vectors follows from the already proved Clifford
norm identity; it does not require faithfulness on the entire Clifford algebra. -/
theorem symbol_injective : Function.Injective symbol := by
  have hzero (v : EuclideanSpace ℝ (Fin 4)) (hv : symbol v = 0) : v = 0 := by
    have hf : fiberSymbol v = 0 := by rw [fiberSymbol_eq, hv, map_zero]
    have hn := norm_fiberSymbol_sq v (EuclideanSpace.single 0 1)
    simp only [hf, LinearMap.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, PiLp.norm_single, norm_one,
      one_pow, mul_one] at hn
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn.symm)
  intro v w hvw
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, hvw, sub_self]

/-- The universal Clifford vector inclusion is injective in this model. -/
theorem cliffordVector_injective :
    Function.Injective (CliffordAlgebra.ι
      (negativeMetricQuadraticForm (EuclideanSpace ℝ (Fin 4)))) := by
  intro v w hvw
  apply symbol_injective
  change cliffordSymbol v = cliffordSymbol w at hvw
  simpa only [representation_symbol] using congrArg representation hvw

/-- Conjugation by a genuine spin element gives a uniquely determined tangent
vector. Membership in the vector image is a proved upstream theorem. -/
def spinTangentAction (s : CliffordSpin4) (v : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  Classical.choose (spinGroup.conjAct_smul_ι_mem_range_ι
    (x := spinGroup.toUnits s) s.property v)

/-- The defining tangent action satisfies actual Clifford-algebra covariance. -/
theorem spinTangentAction_clifford (s : CliffordSpin4)
    (v : EuclideanSpace ℝ (Fin 4)) :
    cliffordSymbol (spinTangentAction s v) =
      (s : RealClifford4) * cliffordSymbol v * (s⁻¹ : CliffordSpin4) := by
  exact Classical.choose_spec (spinGroup.conjAct_smul_ι_mem_range_ι
    (x := spinGroup.toUnits s) s.property v)

/-- Covariance of the concrete Clifford matrices follows from the universal
representation, rather than being a field of transition data. -/
theorem spinTangentAction_symbol (s : CliffordSpin4)
    (v : EuclideanSpace ℝ (Fin 4)) :
    symbol (spinTangentAction s v) =
      (spinMatrixRepresentation s : SpinMatrix) * symbol v *
        (spinMatrixRepresentation s⁻¹ : SpinMatrix) := by
  have h := congrArg representation (spinTangentAction_clifford s v)
  change symbol (spinTangentAction s v) = representation (s : RealClifford4) *
    symbol v * representation (s⁻¹ : CliffordSpin4)
  simpa only [map_mul, representation_symbol] using h

@[simp] theorem spinTangentAction_one (v : EuclideanSpace ℝ (Fin 4)) :
    spinTangentAction 1 v = v := by
  apply cliffordVector_injective
  change cliffordSymbol (spinTangentAction 1 v) = cliffordSymbol v
  simp [spinTangentAction_clifford]

theorem spinTangentAction_mul (s t : CliffordSpin4) (v : EuclideanSpace ℝ (Fin 4)) :
    spinTangentAction (s * t) v = spinTangentAction s (spinTangentAction t v) := by
  apply cliffordVector_injective
  change cliffordSymbol (spinTangentAction (s * t) v) =
    cliffordSymbol (spinTangentAction s (spinTangentAction t v))
  simp only [spinTangentAction_clifford, mul_inv_rev, Submonoid.coe_mul, mul_assoc]


/-- The tangent conjugation is a genuine real-linear automorphism. -/
def spinTangentLinearEquiv (s : CliffordSpin4) :
    EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun := spinTangentAction s
  invFun := spinTangentAction s⁻¹
  left_inv v := by rw [← spinTangentAction_mul, inv_mul_cancel, spinTangentAction_one]
  right_inv v := by rw [← spinTangentAction_mul, mul_inv_cancel, spinTangentAction_one]
  map_add' v w := by
    apply symbol_injective
    simp only [spinTangentAction_symbol, map_add, mul_add, add_mul]
  map_smul' r v := by
    apply symbol_injective
    simp only [spinTangentAction_symbol, map_smul, mul_smul_comm, smul_mul_assoc,
      RingHom.id_apply]

/-- Conjugation by a spin element preserves the Euclidean norm. -/
theorem spinTangentAction_norm (s : CliffordSpin4) (v : EuclideanSpace ℝ (Fin 4)) :
    ‖spinTangentAction s v‖ = ‖v‖ := by
  have hinv : ((s⁻¹ : CliffordSpin4) : RealClifford4) * (s : RealClifford4) = 1 :=
    congrArg Subtype.val (inv_mul_cancel s)
  have hmul : (s : RealClifford4) * ((s⁻¹ : CliffordSpin4) : RealClifford4) = 1 :=
    congrArg Subtype.val (mul_inv_cancel s)
  have heq : (-‖spinTangentAction s v‖ ^ 2) • (1 : RealClifford4) =
      (-‖v‖ ^ 2) • (1 : RealClifford4) := by
    rw [← cliffordSymbol_sq, spinTangentAction_clifford]
    calc
      _ = (s : RealClifford4) * cliffordSymbol v *
          (((s⁻¹ : CliffordSpin4) : RealClifford4) * s) *
          cliffordSymbol v * (s⁻¹ : CliffordSpin4) := by simp only [mul_assoc]
      _ = (s : RealClifford4) * (cliffordSymbol v * cliffordSymbol v) *
          (s⁻¹ : CliffordSpin4) := by rw [hinv, mul_one]; simp only [mul_assoc]
      _ = _ := by rw [cliffordSymbol_sq, mul_smul_comm, mul_one, smul_mul_assoc, hmul]
  have hr := congrArg (fun a : RealClifford4 => Complex.re (representation a 0 0)) heq
  simp only [map_smul, map_one, Matrix.smul_apply, Matrix.one_apply_eq,
    Complex.real_smul, mul_one, Complex.ofReal_re] at hr
  nlinarith [norm_nonneg v, norm_nonneg (spinTangentAction s v)]

/-- The tangent action is orthogonal; positivity and covering surjectivity are
separate statements, not assumptions in this map. -/
def spinTangentIsometry : CliffordSpin4 →*
    (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) where
  toFun s := { spinTangentLinearEquiv s with norm_map' := spinTangentAction_norm s }
  map_one' := by apply LinearIsometryEquiv.ext; intro v; exact spinTangentAction_one v
  map_mul' s t := by apply LinearIsometryEquiv.ext; intro v; exact spinTangentAction_mul s t v

/-- The central negative scalar belongs to the genuine spin group: it is the
square of a unit vector in the Clifford Lipschitz group and is even. -/
def spinNegOne : CliffordSpin4 := by
  let e : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hc : cliffordSymbol e * cliffordSymbol e = (-1 : RealClifford4) := by
    simpa [he] using cliffordSymbol_sq e
  let u : RealClifford4ˣ :=
    ⟨cliffordSymbol e, -cliffordSymbol e,
      by rw [mul_neg, hc, neg_neg], by rw [neg_mul, hc, neg_neg]⟩
  have hu : u ∈ lipschitzGroup
      (negativeMetricQuadraticForm (EuclideanSpace ℝ (Fin 4))) :=
    Subgroup.subset_closure ⟨e, rfl⟩
  refine ⟨-1, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact ⟨u * u, mul_mem hu hu, hc⟩
  · constructor <;> simp
  · exact (CliffordAlgebra.even _).neg_mem (one_mem _)

@[simp] theorem spinNegOne_coe : (spinNegOne : RealClifford4) = -1 := rfl

@[simp] theorem spinNegOne_sq : spinNegOne * spinNegOne = 1 := by
  apply Subtype.ext
  change (-1 : RealClifford4) * -1 = 1
  simp

theorem spinNegOne_commute (s : CliffordSpin4) : spinNegOne * s = s * spinNegOne := by
  apply Subtype.ext
  change (-1 : RealClifford4) * s = (s : RealClifford4) * -1
  simp

@[simp] theorem spinMatrixRepresentation_negOne :
    (spinMatrixRepresentation spinNegOne : SpinMatrix) = -1 := by
  change representation (-1 : RealClifford4) = -1
  simp

/-- The nontrivial diagonal central element in `Spin(4) × U(1)`. -/
def spinCDiagonalSign : CliffordSpin4 × Circle := (spinNegOne, -1)

@[simp] theorem spinCDiagonalSign_sq : spinCDiagonalSign * spinCDiagonalSign = 1 := by
  apply Prod.ext
  · exact spinNegOne_sq
  · change (-1 : Circle) * -1 = 1
    simp

/-- The actual diagonal subgroup `{(1,1),(-1,-1)}`. -/
def spinCDiagonal : Subgroup (CliffordSpin4 × Circle) where
  carrier := {p | p = 1 ∨ p = spinCDiagonalSign}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp [spinCDiagonalSign_sq]
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl (inv_one)
    · exact Or.inr (inv_eq_of_mul_eq_one_right spinCDiagonalSign_sq)

instance spinCDiagonal_normal : spinCDiagonal.Normal := by
  apply Subgroup.normal_of_le_center
  rintro a (rfl | rfl)
  · exact one_mem _
  · rw [Subgroup.mem_center_iff]
    intro p
    apply Prod.ext
    · exact (spinNegOne_commute p.1).symm
    · exact mul_comm _ _

/-- The algebraic spin-c group, using the genuine Clifford spin group and the
specified diagonal central quotient. No lift or surjectivity theorem is hidden
in this definition. -/
abbrev CliffordSpinC4 := (CliffordSpin4 × Circle) ⧸ spinCDiagonal

/-- The determinant character before taking the diagonal quotient. -/
def spinCDeterminantCover : CliffordSpin4 × Circle →* Circle where
  toFun p := p.2 ^ 2
  map_one' := by simp
  map_mul' p q := by simp [mul_pow]

/-- The determinant character has weight two and descends through the quotient. -/
def spinCDeterminant : CliffordSpinC4 →* Circle :=
  QuotientGroup.lift spinCDiagonal spinCDeterminantCover (by
    rintro p (rfl | rfl)
    · exact map_one _
    · change (-1 : Circle) ^ 2 = 1
      simp)

@[simp] theorem spinCDeterminant_mk (s : CliffordSpin4) (z : Circle) :
    spinCDeterminant (QuotientGroup.mk (s, z)) = z ^ 2 := rfl

/-- The spinor representation on the covering product, with circle weight one. -/
def spinCMatrixCover : CliffordSpin4 × Circle →* unitary SpinMatrix where
  toFun p := ⟨(p.2 : ℂ) • (spinMatrixRepresentation p.1 : SpinMatrix), by
    have hz : star (p.2 : ℂ) * (p.2 : ℂ) = 1 := by
      change conj (p.2 : ℂ) * (p.2 : ℂ) = 1
      rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
      exact inv_mul_cancel₀ (Circle.coe_ne_zero _)
    have hz' : (p.2 : ℂ) * star (p.2 : ℂ) = 1 := by rw [mul_comm]; exact hz
    constructor
    · change ((p.2 : ℂ) • (spinMatrixRepresentation p.1 : SpinMatrix))ᴴ *
        ((p.2 : ℂ) • (spinMatrixRepresentation p.1 : SpinMatrix)) = 1
      rw [Matrix.conjTranspose_smul, smul_mul_smul_comm]
      change (star (p.2 : ℂ) * (p.2 : ℂ)) •
        (star (spinMatrixRepresentation p.1 : SpinMatrix) *
          (spinMatrixRepresentation p.1 : SpinMatrix)) = 1
      rw [(spinMatrixRepresentation p.1).property.1, hz, one_smul]
    · change ((p.2 : ℂ) • (spinMatrixRepresentation p.1 : SpinMatrix)) *
        ((p.2 : ℂ) • (spinMatrixRepresentation p.1 : SpinMatrix))ᴴ = 1
      rw [Matrix.conjTranspose_smul, smul_mul_smul_comm]
      change ((p.2 : ℂ) * star (p.2 : ℂ)) •
        ((spinMatrixRepresentation p.1 : SpinMatrix) *
          star (spinMatrixRepresentation p.1 : SpinMatrix)) = 1
      rw [(spinMatrixRepresentation p.1).property.2, hz', one_smul]⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' p q := by
    apply Subtype.ext
    change ((p.2 * q.2 : Circle) : ℂ) •
      (spinMatrixRepresentation (p.1 * q.1) : SpinMatrix) = _
    rw [Circle.coe_mul, map_mul]
    change ((p.2 : ℂ) * (q.2 : ℂ)) •
      ((spinMatrixRepresentation p.1 : SpinMatrix) *
        (spinMatrixRepresentation q.1 : SpinMatrix)) =
      ((p.2 : ℂ) • (spinMatrixRepresentation p.1 : SpinMatrix)) *
        ((q.2 : ℂ) • (spinMatrixRepresentation q.1 : SpinMatrix))
    rw [smul_mul_smul_comm]

/-- The genuine spin-c representation obtained by descending the product representation. -/
def spinCMatrixRepresentation : CliffordSpinC4 →* unitary SpinMatrix :=
  QuotientGroup.lift spinCDiagonal spinCMatrixCover (by
    rintro p (rfl | rfl)
    · exact map_one _
    · apply Subtype.ext
      change (-1 : ℂ) • (spinMatrixRepresentation spinNegOne : SpinMatrix) = 1
      rw [spinMatrixRepresentation_negOne]
      simp)

@[simp] theorem spinCMatrixRepresentation_mk (s : CliffordSpin4) (z : Circle) :
    (spinCMatrixRepresentation (QuotientGroup.mk (s, z)) : SpinMatrix) =
      (z : ℂ) • (spinMatrixRepresentation s : SpinMatrix) := rfl

/-- The descended spin-c action preserves the same actual chirality. -/
theorem spinCMatrixRepresentation_chirality (g : CliffordSpinC4) :
    chirality * (spinCMatrixRepresentation g : SpinMatrix) =
      (spinCMatrixRepresentation g : SpinMatrix) * chirality := by
  induction g using Quotient.inductionOn' with
  | h p =>
    rw [spinCMatrixRepresentation_mk, mul_smul_comm, smul_mul_assoc,
      spinMatrixRepresentation_chirality]

/-- Central gauge transformations as actual elements of the spin-c quotient. -/
def spinCCentralCircle : Circle →* CliffordSpinC4 :=
  (QuotientGroup.mk' spinCDiagonal).comp
    { toFun := fun z => (1, z)
      map_one' := rfl
      map_mul' := fun _ _ => Prod.ext (one_mul _).symm rfl }

@[simp] theorem spinCCentralCircle_determinant (z : Circle) :
    spinCDeterminant (spinCCentralCircle z) = z ^ 2 := rfl

@[simp] theorem spinCCentralCircle_matrix (z : Circle) :
    (spinCMatrixRepresentation (spinCCentralCircle z) : SpinMatrix) =
      (z : ℂ) • (1 : SpinMatrix) := by
  change (z : ℂ) • (spinMatrixRepresentation 1 : SpinMatrix) = _
  rw [map_one]
  rfl

@[simp] theorem spinTangentIsometry_negOne : spinTangentIsometry spinNegOne = 1 := by
  apply LinearIsometryEquiv.ext
  intro v
  apply cliffordVector_injective
  change cliffordSymbol (spinTangentAction spinNegOne v) = cliffordSymbol v
  rw [spinTangentAction_clifford]
  have hi : spinNegOne⁻¹ = spinNegOne := inv_eq_of_mul_eq_one_right spinNegOne_sq
  rw [hi, spinNegOne_coe]
  simp

/-- The actual orthogonal tangent action descends through the diagonal quotient. -/
def spinCTangentIsometry : CliffordSpinC4 →*
    (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :=
  QuotientGroup.lift spinCDiagonal
    (spinTangentIsometry.comp (MonoidHom.fst _ _)) (by
      rintro p (rfl | rfl)
      · exact map_one _
      · exact spinTangentIsometry_negOne)

@[simp] theorem spinCTangentIsometry_mk (s : CliffordSpin4) (z : Circle) :
    spinCTangentIsometry (QuotientGroup.mk (s, z)) = spinTangentIsometry s := rfl

@[simp] theorem spinCCentralCircle_tangent (z : Circle) :
    spinCTangentIsometry (spinCCentralCircle z) = 1 := by
  change spinTangentIsometry 1 = 1
  exact map_one _

/-- Clifford covariance of the genuine spin representation, without an inverse
on the right, suitable for associated-bundle descent. -/
theorem spinMatrixRepresentation_covariance (s : CliffordSpin4)
    (v : EuclideanSpace ℝ (Fin 4)) :
    (spinMatrixRepresentation s : SpinMatrix) * symbol v =
      symbol (spinTangentIsometry s v) * (spinMatrixRepresentation s : SpinMatrix) := by
  have hinv : (spinMatrixRepresentation s⁻¹ : SpinMatrix) *
      (spinMatrixRepresentation s : SpinMatrix) = 1 := by
    change ((spinMatrixRepresentation s⁻¹ * spinMatrixRepresentation s : unitary SpinMatrix) :
      SpinMatrix) = 1
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  change _ = symbol (spinTangentAction s v) * _
  rw [spinTangentAction_symbol]
  simp only [mul_assoc, hinv, mul_one]

/-- The Clifford symbol covariance theorem for actual elements of the genuine
spin-c quotient. It is proved from Clifford conjugation and scalar centrality. -/
theorem spinCMatrixRepresentation_covariance (g : CliffordSpinC4)
    (v : EuclideanSpace ℝ (Fin 4)) :
    (spinCMatrixRepresentation g : SpinMatrix) * symbol v =
      symbol (spinCTangentIsometry g v) * (spinCMatrixRepresentation g : SpinMatrix) := by
  induction g using Quotient.inductionOn' with
  | h p =>
    rw [spinCMatrixRepresentation_mk, spinCTangentIsometry_mk,
      smul_mul_assoc, mul_smul_comm, spinMatrixRepresentation_covariance]

/-- The same genuine representation acting complex-linearly on the existing
Hermitian spinor fiber. -/
def spinCFiberLinearEquiv (g : CliffordSpinC4) : SpinorFiber ≃ₗ[ℂ] SpinorFiber where
  toFun := (spinCMatrixRepresentation g : SpinMatrix).toEuclideanLin
  invFun := (spinCMatrixRepresentation g⁻¹ : SpinMatrix).toEuclideanLin
  left_inv ψ := by
    have h : (spinCMatrixRepresentation g⁻¹ : SpinMatrix) *
        (spinCMatrixRepresentation g : SpinMatrix) = 1 := by
      change ((spinCMatrixRepresentation g⁻¹ * spinCMatrixRepresentation g : unitary SpinMatrix) :
        SpinMatrix) = 1
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    have hp := congrArg (fun A : SpinMatrix => A.toEuclideanLin ψ) h
    simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply, Matrix.toLpLin_one,
      LinearMap.id_apply] using hp
  right_inv ψ := by
    have h : (spinCMatrixRepresentation g : SpinMatrix) *
        (spinCMatrixRepresentation g⁻¹ : SpinMatrix) = 1 := by
      change ((spinCMatrixRepresentation g * spinCMatrixRepresentation g⁻¹ : unitary SpinMatrix) :
        SpinMatrix) = 1
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    have hp := congrArg (fun A : SpinMatrix => A.toEuclideanLin ψ) h
    simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply, Matrix.toLpLin_one,
      LinearMap.id_apply] using hp
  map_add' := map_add _
  map_smul' := map_smul _

/-- Unitarity is inherited from the Clifford adjoint and the actual circle norm. -/
theorem spinCFiberLinearEquiv_inner (g : CliffordSpinC4) (ψ φ : SpinorFiber) :
    inner ℂ (spinCFiberLinearEquiv g ψ) (spinCFiberLinearEquiv g φ) = inner ℂ ψ φ := by
  let A : SpinMatrix := spinCMatrixRepresentation g
  have h : Aᴴ * A = 1 := (spinCMatrixRepresentation g).property.1
  change inner ℂ (A.toEuclideanLin ψ) (A.toEuclideanLin φ) = _
  rw [← LinearMap.adjoint_inner_right]
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  change inner ℂ ψ ((Aᴴ.toEuclideanLin.comp A.toEuclideanLin) φ) = _
  rw [← Matrix.toLpLin_mul_same, h, Matrix.toLpLin_one, LinearMap.id_apply]

/-- The genuine spin-c representation on the fixed Hermitian fiber. -/
def spinCFiberRepresentation : CliffordSpinC4 →* (SpinorFiber ≃ₗᵢ[ℂ] SpinorFiber) where
  toFun g := (spinCFiberLinearEquiv g).isometryOfInner (spinCFiberLinearEquiv_inner g)
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro ψ
    change (spinCMatrixRepresentation 1 : SpinMatrix).toEuclideanLin ψ = ψ
    rw [map_one]
    exact congrArg (fun T : Module.End ℂ SpinorFiber => T ψ) (Matrix.toLpLin_one 2)
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro ψ
    change (spinCMatrixRepresentation (g * h) : SpinMatrix).toEuclideanLin ψ =
      (spinCMatrixRepresentation g : SpinMatrix).toEuclideanLin
        ((spinCMatrixRepresentation h : SpinMatrix).toEuclideanLin ψ)
    have hm := congrArg (fun a : unitary SpinMatrix => (a : SpinMatrix).toEuclideanLin ψ)
      (map_mul spinCMatrixRepresentation g h)
    simpa only [Submonoid.coe_mul, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using hm

theorem spinCFiberRepresentation_apply (g : CliffordSpinC4) (ψ : SpinorFiber) :
    spinCFiberRepresentation g ψ =
      (spinCMatrixRepresentation g : SpinMatrix).toEuclideanLin ψ := rfl

/-- Chirality preservation on the actual fiber, not an abstract assigned grading. -/
theorem spinCFiberRepresentation_chirality (g : CliffordSpinC4) (ψ : SpinorFiber) :
    fiberChirality (spinCFiberRepresentation g ψ) =
      spinCFiberRepresentation g (fiberChirality ψ) := by
  have h := congrArg (fun A : SpinMatrix => A.toEuclideanLin ψ)
    (spinCMatrixRepresentation_chirality g)
  simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    spinCFiberRepresentation_apply, fiberChirality] using h

/-- Clifford multiplication descends through the actual tangent and spinor actions. -/
theorem spinCFiberRepresentation_covariance (g : CliffordSpinC4)
    (v : EuclideanSpace ℝ (Fin 4)) (ψ : SpinorFiber) :
    spinCFiberRepresentation g (fiberSymbol v ψ) =
      fiberSymbol (spinCTangentIsometry g v) (spinCFiberRepresentation g ψ) := by
  have h := congrArg (fun A : SpinMatrix => A.toEuclideanLin ψ)
    (spinCMatrixRepresentation_covariance g v)
  simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply, fiberSymbol_eq,
    spinCFiberRepresentation_apply] using h

/-- Central gauge transformations have spinor weight one on the actual fiber. -/
@[simp] theorem spinCCentralCircle_fiber (z : Circle) (ψ : SpinorFiber) :
    spinCFiberRepresentation (spinCCentralCircle z) ψ = (z : ℂ) • ψ := by
  change (spinCMatrixRepresentation (spinCCentralCircle z) : SpinMatrix).toEuclideanLin ψ = _
  rw [spinCCentralCircle_matrix, map_smul, Matrix.toLpLin_one]
  rfl

/-- The supertrace detects the oriented four-volume of real Clifford vectors. -/
theorem supertrace_four_symbols (v : Fin 4 → EuclideanSpace ℝ (Fin 4)) :
    supertrace (symbol (v 0) * symbol (v 1) * symbol (v 2) * symbol (v 3)) =
      (-4 : ℂ) * Matrix.det (fun i j : Fin 4 => (v j i : ℂ)) := by
  rw [Matrix.det_succ_row_zero (fun i j : Fin 4 => (v j i : ℂ))]
  simp [Matrix.det_fin_three, Matrix.submatrix, Fin.sum_univ_succ,
    supertrace_eq, symbol, symbolComplex, clifford, Fin.succAbove]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Supertrace is invariant under the genuine spin-c conjugation because
chirality commutation has already been proved. -/
theorem spinCMatrixRepresentation_supertrace (g : CliffordSpinC4) (A : SpinMatrix) :
    supertrace ((spinCMatrixRepresentation g : SpinMatrix) * A *
      (spinCMatrixRepresentation g⁻¹ : SpinMatrix)) = supertrace A := by
  have hinv : (spinCMatrixRepresentation g⁻¹ : SpinMatrix) *
      (spinCMatrixRepresentation g : SpinMatrix) = 1 := by
    change ((spinCMatrixRepresentation g⁻¹ * spinCMatrixRepresentation g : unitary SpinMatrix) :
      SpinMatrix) = 1
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  unfold supertrace
  rw [← mul_assoc, ← mul_assoc, spinCMatrixRepresentation_chirality]
  rw [mul_assoc (spinCMatrixRepresentation g : SpinMatrix) chirality A,
    Matrix.trace_mul_cycle]
  rw [← mul_assoc, hinv, one_mul]

/-- Genuine spin-c tangent transformations preserve the prescribed standard
orientation. This is a derived determinant theorem, not an input field. -/
theorem spinCTangentIsometry_det (g : CliffordSpinC4) :
    Matrix.det (fun i j : Fin 4 => spinCTangentIsometry g (EuclideanSpace.single j 1) i) = 1 := by
  let v : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun j =>
    spinCTangentIsometry g (EuclideanSpace.single j 1)
  let U : SpinMatrix := spinCMatrixRepresentation g
  let W : SpinMatrix := spinCMatrixRepresentation g⁻¹
  have hUW : U * W = 1 := by
    change ((spinCMatrixRepresentation g * spinCMatrixRepresentation g⁻¹ : unitary SpinMatrix) :
      SpinMatrix) = 1
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  have hb (i : Fin 4) : symbol (v i) * U = U * clifford i := by
    have h := (spinCMatrixRepresentation_covariance g (EuclideanSpace.single i 1)).symm
    simpa only [← representation_basis, representation_symbol] using h
  have hv : (symbol (v 0) * symbol (v 1) * symbol (v 2) * symbol (v 3)) * U =
      U * (clifford 0 * clifford 1 * clifford 2 * clifford 3) := by
    calc
      _ = (symbol (v 0) * symbol (v 1) * symbol (v 2)) *
          (U * clifford 3) := by rw [mul_assoc, hb]
      _ = (symbol (v 0) * symbol (v 1)) * (U * clifford 2) * clifford 3 := by
        rw [← mul_assoc, mul_assoc (symbol (v 0) * symbol (v 1)), hb]
      _ = symbol (v 0) * (U * clifford 1) * clifford 2 * clifford 3 := by
        rw [← mul_assoc, mul_assoc (symbol (v 0)), hb]
      _ = _ := by rw [← mul_assoc, hb]; simp only [mul_assoc]
  have hv' : symbol (v 0) * symbol (v 1) * symbol (v 2) * symbol (v 3) =
      U * (clifford 0 * clifford 1 * clifford 2 * clifford 3) * W := by
    have h := congrArg (fun A : SpinMatrix => A * W) hv
    simpa only [mul_assoc, hUW, mul_one] using h
  have ht := supertrace_four_symbols v
  rw [hv', spinCMatrixRepresentation_supertrace, supertrace_volume] at ht
  have hc : Matrix.det (fun i j : Fin 4 => (v j i : ℂ)) = 1 := by
    linear_combination (1 / 4 : ℂ) * ht
  have hmap : Matrix.det (fun i j : Fin 4 => (v j i : ℂ)) =
      ((Matrix.det (fun i j : Fin 4 => v j i) : ℝ) : ℂ) :=
    (RingHom.map_det Complex.ofRealHom _).symm
  rw [hmap] at hc
  exact Complex.ofReal_injective hc

/-- The standard two quaternionic blocks of an even real Clifford element,
written in the existing chirality coordinate order `(0,3)` and `(1,2)`. -/
private def evenBlockMatrix (a b c d : ℂ) : SpinMatrix :=
  !![a, 0, 0, b; 0, c, d, 0; 0, -conj d, conj c, 0; -conj b, 0, 0, conj a]

private theorem evenBlockMatrix_add (a b c d e f h k : ℂ) :
    evenBlockMatrix a b c d + evenBlockMatrix e f h k =
      evenBlockMatrix (a + e) (b + f) (c + h) (d + k) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evenBlockMatrix] <;> ring

private theorem evenBlockMatrix_mul (a b c d e f h k : ℂ) :
    evenBlockMatrix a b c d * evenBlockMatrix e f h k =
      evenBlockMatrix (a * e - b * conj f) (a * f + b * conj e)
        (c * h - d * conj k) (c * k + d * conj h) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evenBlockMatrix, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

private theorem symbol_pair_evenBlock (v w : EuclideanSpace ℝ (Fin 4)) :
    ∃ a b c d : ℂ, symbol v * symbol w = evenBlockMatrix a b c d := by
  refine ⟨(symbol v * symbol w) 0 0, (symbol v * symbol w) 0 3,
    (symbol v * symbol w) 1 1, (symbol v * symbol w) 1 2, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evenBlockMatrix, symbol, symbolComplex, clifford, Matrix.mul_apply,
      Fin.sum_univ_succ] <;> ring

private theorem representation_evenBlock (a : RealClifford4)
    (ha : a ∈ CliffordAlgebra.even
      (negativeMetricQuadraticForm (EuclideanSpace ℝ (Fin 4)))) :
    ∃ b c d e : ℂ, representation a = evenBlockMatrix b c d e := by
  induction a, ha using CliffordAlgebra.even_induction with
  | algebraMap r =>
    refine ⟨r, 0, r, 0, ?_⟩
    rw [AlgHom.commutes]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [evenBlockMatrix, Algebra.algebraMap_eq_smul_one]
  | add a b ha hb hca hcb =>
    obtain ⟨c, d, e, f, hc⟩ := hca
    obtain ⟨h, i, j, k, hh⟩ := hcb
    refine ⟨c + h, d + i, e + j, f + k, ?_⟩
    rw [map_add, hc, hh, evenBlockMatrix_add]
  | ι_mul_ι_mul v w a ha hca =>
    obtain ⟨c, d, e, f, hc⟩ := hca
    obtain ⟨h, i, j, k, hh⟩ := symbol_pair_evenBlock v w
    change ∃ b c d e, representation (cliffordSymbol v * cliffordSymbol w * a) = _
    simp only [map_mul, representation_symbol, hc, hh, evenBlockMatrix_mul]
    exact ⟨_, _, _, _, rfl⟩

/-- The positive-chirality coordinate matrix is the actual restriction to the
previously constructed positive spinor fiber, expressed in its rank-two basis. -/
def positiveMatrix (A : SpinMatrix) : Matrix (Fin 2) (Fin 2) ℂ :=
  A.submatrix ![0, 3] ![0, 3]

/-- The negative-chirality coordinate matrix in its existing rank-two basis. -/
def negativeMatrix (A : SpinMatrix) : Matrix (Fin 2) (Fin 2) ℂ :=
  A.submatrix ![1, 2] ![1, 2]

/-- Each chiral block of the genuine spin representation has determinant one. -/
theorem spinMatrixRepresentation_chiral_det (s : CliffordSpin4) :
    (positiveMatrix (spinMatrixRepresentation s)).det = 1 ∧
      (negativeMatrix (spinMatrixRepresentation s)).det = 1 := by
  obtain ⟨a, b, c, d, h⟩ := representation_evenBlock (s : RealClifford4) s.property.2
  change (positiveMatrix (representation (s : RealClifford4))).det = 1 ∧
    (negativeMatrix (representation (s : RealClifford4))).det = 1
  have hu : representation (s : RealClifford4) *
      (representation (s : RealClifford4))ᴴ = 1 := (spinMatrixRepresentation s).property.2
  rw [h] at hu ⊢
  have h0 := congrArg (fun A : SpinMatrix => A 0 0) hu
  have h1 := congrArg (fun A : SpinMatrix => A 1 1) hu
  simp [evenBlockMatrix, Matrix.mul_apply, Fin.sum_univ_succ,
    Matrix.conjTranspose_apply] at h0 h1
  constructor
  · simpa [positiveMatrix, Matrix.det_fin_two, evenBlockMatrix, Matrix.submatrix] using h0
  · simpa [negativeMatrix, Matrix.det_fin_two, evenBlockMatrix, Matrix.submatrix] using h1

/-- The determinant character of the actual positive and negative spinor
representations is precisely the weight-two character of the quotient. -/
theorem spinCMatrixRepresentation_chiral_det (g : CliffordSpinC4) :
    (positiveMatrix (spinCMatrixRepresentation g)).det = (spinCDeterminant g : ℂ) ∧
      (negativeMatrix (spinCMatrixRepresentation g)).det = (spinCDeterminant g : ℂ) := by
  induction g using Quotient.inductionOn' with
  | h p =>
    obtain ⟨hp, hn⟩ := spinMatrixRepresentation_chiral_det p.1
    have hpos : positiveMatrix (spinCMatrixRepresentation (QuotientGroup.mk p)) =
        (p.2 : ℂ) • positiveMatrix (spinMatrixRepresentation p.1) := rfl
    have hneg : negativeMatrix (spinCMatrixRepresentation (QuotientGroup.mk p)) =
        (p.2 : ℂ) • negativeMatrix (spinMatrixRepresentation p.1) := rfl
    rw [hpos, hneg, Matrix.det_smul, Matrix.det_smul, hp, hn]
    change (p.2 : ℂ) ^ 2 * 1 = ((p.2 ^ 2 : Circle) : ℂ) ∧
      (p.2 : ℂ) ^ 2 * 1 = ((p.2 ^ 2 : Circle) : ℂ)
    simp

/-- The positive coordinate block acts by the existing embedding and projection. -/
theorem positiveMatrix_apply (A : SpinMatrix) (z : EuclideanSpace ℂ (Fin 2)) :
    (positiveMatrix A).toEuclideanLin z =
      positiveProjection (A.toEuclideanLin (positiveEmbedding z)) := by
  ext i
  fin_cases i <;>
    simp [positiveMatrix, Matrix.submatrix, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, positiveProjection_apply, positiveEmbedding_apply]

/-- The negative coordinate block acts by the existing embedding and projection. -/
theorem negativeMatrix_apply (A : SpinMatrix) (z : EuclideanSpace ℂ (Fin 2)) :
    (negativeMatrix A).toEuclideanLin z =
      negativeProjection (A.toEuclideanLin (negativeEmbedding z)) := by
  ext i
  fin_cases i <;>
    simp [negativeMatrix, Matrix.submatrix, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, negativeProjection_apply, negativeEmbedding_apply]

theorem spinCFiberRepresentation_mem_positive (g : CliffordSpinC4)
    {ψ : SpinorFiber} (hψ : ψ ∈ positiveSpinors) :
    spinCFiberRepresentation g ψ ∈ positiveSpinors := by
  rw [positiveSpinors, Module.End.mem_eigenspace_iff] at hψ ⊢
  rw [spinCFiberRepresentation_chirality, hψ, map_smul]

theorem spinCFiberRepresentation_mem_negative (g : CliffordSpinC4)
    {ψ : SpinorFiber} (hψ : ψ ∈ negativeSpinors) :
    spinCFiberRepresentation g ψ ∈ negativeSpinors := by
  rw [negativeSpinors, Module.End.mem_eigenspace_iff] at hψ ⊢
  rw [spinCFiberRepresentation_chirality, hψ, map_smul]

/-- Restriction of the actual spin-c action to the actual positive eigenspace. -/
def spinCPositiveEquiv (g : CliffordSpinC4) : positiveSpinors ≃ₗᵢ[ℂ] positiveSpinors where
  toLinearEquiv :=
    { toFun := fun ψ => ⟨spinCFiberRepresentation g ψ,
        spinCFiberRepresentation_mem_positive g ψ.property⟩
      invFun := fun ψ => ⟨spinCFiberRepresentation g⁻¹ ψ,
        spinCFiberRepresentation_mem_positive g⁻¹ ψ.property⟩
      left_inv := fun ψ => Subtype.ext (by
        change (spinCFiberRepresentation g⁻¹ * spinCFiberRepresentation g) (ψ : SpinorFiber) = ψ
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl)
      right_inv := fun ψ => Subtype.ext (by
        change (spinCFiberRepresentation g * spinCFiberRepresentation g⁻¹) (ψ : SpinorFiber) = ψ
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl)
      map_add' := fun ψ φ =>
        Subtype.ext (map_add (spinCFiberRepresentation g) (ψ : SpinorFiber) (φ : SpinorFiber))
      map_smul' := fun r ψ =>
        Subtype.ext (map_smul (spinCFiberRepresentation g) r (ψ : SpinorFiber)) }
  norm_map' ψ := (spinCFiberRepresentation g).norm_map ψ

/-- Restriction of the actual spin-c action to the actual negative eigenspace. -/
def spinCNegativeEquiv (g : CliffordSpinC4) : negativeSpinors ≃ₗᵢ[ℂ] negativeSpinors where
  toLinearEquiv :=
    { toFun := fun ψ => ⟨spinCFiberRepresentation g ψ,
        spinCFiberRepresentation_mem_negative g ψ.property⟩
      invFun := fun ψ => ⟨spinCFiberRepresentation g⁻¹ ψ,
        spinCFiberRepresentation_mem_negative g⁻¹ ψ.property⟩
      left_inv := fun ψ => Subtype.ext (by
        change (spinCFiberRepresentation g⁻¹ * spinCFiberRepresentation g) (ψ : SpinorFiber) = ψ
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl)
      right_inv := fun ψ => Subtype.ext (by
        change (spinCFiberRepresentation g * spinCFiberRepresentation g⁻¹) (ψ : SpinorFiber) = ψ
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl)
      map_add' := fun ψ φ =>
        Subtype.ext (map_add (spinCFiberRepresentation g) (ψ : SpinorFiber) (φ : SpinorFiber))
      map_smul' := fun r ψ =>
        Subtype.ext (map_smul (spinCFiberRepresentation g) r (ψ : SpinorFiber)) }
  norm_map' ψ := (spinCFiberRepresentation g).norm_map ψ

/-- The positive determinant character is that of the actual chiral fiber,
independent of the matrix presentation. -/
theorem spinCPositiveEquiv_det (g : CliffordSpinC4) :
    LinearMap.det (spinCPositiveEquiv g).toLinearMap = (spinCDeterminant g : ℂ) := by
  have hc : positiveSpinorEquiv.symm.toLinearMap ∘ₗ (spinCPositiveEquiv g).toLinearMap ∘ₗ
      positiveSpinorEquiv.toLinearMap =
      (positiveMatrix (spinCMatrixRepresentation g)).toEuclideanLin := by
    apply LinearMap.ext
    intro z
    simpa [positiveSpinorEquiv, spinCPositiveEquiv, spinCFiberRepresentation_apply]
      using (positiveMatrix_apply (spinCMatrixRepresentation g) z).symm
  have hd := LinearMap.det_conj (spinCPositiveEquiv g).toLinearMap positiveSpinorEquiv.symm
  rw [LinearEquiv.symm_symm, hc, LinearMap.det_toLpLin] at hd
  rw [← hd]
  exact (spinCMatrixRepresentation_chiral_det g).1

/-- The negative determinant character agrees with the same determinant line. -/
theorem spinCNegativeEquiv_det (g : CliffordSpinC4) :
    LinearMap.det (spinCNegativeEquiv g).toLinearMap = (spinCDeterminant g : ℂ) := by
  have hc : negativeSpinorEquiv.symm.toLinearMap ∘ₗ (spinCNegativeEquiv g).toLinearMap ∘ₗ
      negativeSpinorEquiv.toLinearMap =
      (negativeMatrix (spinCMatrixRepresentation g)).toEuclideanLin := by
    apply LinearMap.ext
    intro z
    simpa [negativeSpinorEquiv, spinCNegativeEquiv, spinCFiberRepresentation_apply]
      using (negativeMatrix_apply (spinCMatrixRepresentation g) z).symm
  have hd := LinearMap.det_conj (spinCNegativeEquiv g).toLinearMap negativeSpinorEquiv.symm
  rw [LinearEquiv.symm_symm, hc, LinearMap.det_toLpLin] at hd
  rw [← hd]
  exact (spinCMatrixRepresentation_chiral_det g).2

end
end IndexTheory.Index.Spin4
