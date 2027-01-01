import IndexTheory.Index.SpinCTransition4
import IndexTheory.Index.SpinWeitzenbock4
import IndexTheory.Index.HodgeStar4
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The actual four-dimensional Seiberg–Witten quadratic map

The real coefficients below describe a self-dual real two-form; multiplication
by i gives the imaginary determinant-curvature two-form. We choose precisely
`c(q(ψ))|S+ = (ψ ψ*)₀`, with the trace-free part in complex rank two. Thus the
positive Lichnerowicz curvature term `(1/2)c(q(ψ))` contributes `‖ψ‖² ψ / 4`.
The heat-potential convention has the opposite sign and is not used here.

The form and its norm use the existing continuous alternating maps and exterior
metric, not the ordered tensor norm. This is local moving-frame geometry, not
a global spin-c structure, moduli space, or compactness theorem.
-/
namespace IndexTheory.Index.Spin4
noncomputable section
open scoped Matrix ComplexConjugate
open TwoFormRepresentation4

/-- Every two-form coefficient is recovered from its full Clifford action. -/
theorem twoFormClifford_trace_extract (F : Fin 6 → ℂ) (p : Fin 6) :
    Matrix.trace (bivector p * twoFormClifford F) = -4 * F p := by
  fin_cases p <;>
    simp [bivector, twoFormClifford_eq, clifford, pairFirst, pairSecond,
      Matrix.trace, Matrix.diag, Fin.sum_univ_succ] <;>
    ring_nf <;> simp [Complex.I_sq]

/-- The actual complex two-form Clifford representation is faithful. This is
useful when descending equivariant Clifford identities to actual form identities. -/
theorem twoFormClifford_injective : Function.Injective twoFormClifford := by
  intro F G h
  ext p
  have ht := congrArg (fun A : SpinMatrix => Matrix.trace (bivector p * A)) h
  rw [twoFormClifford_trace_extract, twoFormClifford_trace_extract] at ht
  exact mul_left_cancel₀ (by norm_num : (-4 : ℂ) ≠ 0) ht

/-- The trace-free rank-one Hermitian endomorphism on the actual positive fiber. -/
def swQuadraticEndomorphism (ψ : positiveSpinors) : Module.End ℂ positiveSpinors :=
  (InnerProductSpace.rankOne ℂ ψ ψ).toLinearMap -
    ((‖ψ‖ ^ 2 : ℝ) / 2 : ℂ) • LinearMap.id

theorem swQuadraticEndomorphism_apply (ψ φ : positiveSpinors) :
    swQuadraticEndomorphism ψ φ =
      inner ℂ ψ φ • ψ - ((‖ψ‖ ^ 2 : ℝ) / 2 : ℂ) • φ := rfl

/-- The six real coefficients of -i times the imaginary quadratic two-form,
in the increasing pair order 01,02,03,12,13,23. -/
def swQuadraticReal (ψ : positiveSpinors) : Fin 6 → ℝ :=
  let z := (ψ : SpinorFiber)
  let d := (Complex.normSq (z 0) - Complex.normSq (z 3)) / 4
  let t := z 0 * star (z 3)
  ![d, t.im / 2, t.re / 2, t.re / 2, -(t.im / 2), d]

/-- Actual imaginary determinant-curvature coefficients. -/
def swQuadratic (ψ : positiveSpinors) : Fin 6 → ℂ :=
  fun p => Complex.I * (swQuadraticReal ψ p : ℂ)

/-- The quadratic form takes values in the imaginary subspace. -/
theorem swQuadratic_imaginary (ψ : positiveSpinors) (p : Fin 6) :
    star (swQuadratic ψ p) = -swQuadratic ψ p := by
  simp [swQuadratic]

/-- Its real coefficient form is genuinely self-dual in the shared star. -/
theorem swQuadraticReal_selfDual (ψ : positiveSpinors) :
    TwoFormRepresentation4.star.mulVec (swQuadraticReal ψ) = swQuadraticReal ψ := by
  ext p
  fin_cases p <;>
    simp [swQuadraticReal, TwoFormRepresentation4.star, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ]

theorem positiveSpinor_norm_sq (ψ : positiveSpinors) :
    ‖ψ‖ ^ 2 = Complex.normSq ((ψ : SpinorFiber) 0) +
      Complex.normSq ((ψ : SpinorFiber) 3) := by
  obtain ⟨h1,h2⟩ := (mem_positiveSpinors (ψ : SpinorFiber)).mp ψ.property
  change ‖(ψ : SpinorFiber)‖ ^ 2 = _
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, h1, h2,
    Complex.normSq_eq_norm_sq]

/-- Correct increasing-pair norm: the ordered tensor norm would be twice this. -/
theorem swQuadraticReal_norm_sq (ψ : positiveSpinors) :
    (∑ p, (swQuadraticReal ψ p) ^ 2) = ‖ψ‖ ^ 4 / 8 := by
  rw [show ‖ψ‖ ^ 4 = (‖ψ‖ ^ 2) ^ 2 by ring, positiveSpinor_norm_sq]
  simp [swQuadraticReal, Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im,
    Complex.normSq_apply]
  ring

/-- The quadratic term scales by the squared scalar norm. -/
theorem swQuadraticReal_smul (z : ℂ) (ψ : positiveSpinors) :
    swQuadraticReal (z • ψ) = Complex.normSq z • swQuadraticReal ψ := by
  ext p
  fin_cases p <;>
    simp [swQuadraticReal, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Pi.smul_apply, smul_eq_mul] <;> ring

/-- The actual residual circle acts with weight one on spinors and trivially on q. -/
theorem swQuadraticReal_circle (z : Circle) (ψ : positiveSpinors) :
    swQuadraticReal ((z : ℂ) • ψ) = swQuadraticReal ψ := by
  calc
    swQuadraticReal ((z : ℂ) • ψ) = Complex.normSq (z : ℂ) • swQuadraticReal ψ :=
      swQuadraticReal_smul (z : ℂ) ψ
    _ = swQuadraticReal ψ := by rw [Circle.normSq_coe, one_smul]

theorem swQuadratic_circle (z : Circle) (ψ : positiveSpinors) :
    swQuadratic ((z : ℂ) • ψ) = swQuadratic ψ := by
  exact congrArg (fun f : Fin 6 → ℝ => fun p => Complex.I * (f p : ℂ))
    (swQuadraticReal_circle z ψ)

private def spinorCoordinate (j : Fin 4) : positiveSpinors →L[ℝ] ℂ :=
  ((PiLp.proj 2 (fun _ : Fin 4 => ℂ) j).comp positiveSpinors.subtypeL).restrictScalars ℝ

private theorem spinorCoordinate_apply (j : Fin 4) (ψ : positiveSpinors) :
    spinorCoordinate j ψ = (ψ : SpinorFiber) j := rfl

/-- The finite-fiber quadratic map is C∞ as a real map. The corresponding
Sobolev section-map theorem additionally requires bounded multiplication. -/
theorem swQuadraticReal_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n swQuadraticReal := by
  have hc (j : Fin 4) : ContDiff ℝ n (fun ψ : positiveSpinors => (ψ : SpinorFiber) j) :=
    (spinorCoordinate j).contDiff
  have hr (j : Fin 4) : ContDiff ℝ n (fun ψ : positiveSpinors => ((ψ : SpinorFiber) j).re) :=
    Complex.reCLM.contDiff.comp (hc j)
  have hi (j : Fin 4) : ContDiff ℝ n (fun ψ : positiveSpinors => ((ψ : SpinorFiber) j).im) :=
    Complex.imCLM.contDiff.comp (hc j)
  apply contDiff_pi.mpr
  intro p
  fin_cases p <;>
    simp [swQuadraticReal, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> fun_prop

/-- Real-linear polarization at a spinor. The cross term is linear in the
variation and uses the same actual coefficient map as the nonlinear equation. -/
def swQuadraticRealDerivative (ψ : positiveSpinors) :
    positiveSpinors →L[ℝ] (Fin 6 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun φ := swQuadraticReal (ψ + φ) - swQuadraticReal ψ - swQuadraticReal φ
      map_add' := by
        intro φ χ
        ext p
        fin_cases p <;>
          simp [swQuadraticReal, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring
      map_smul' := by
        intro r φ
        ext p
        fin_cases p <;>
          simp [swQuadraticReal, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
            Complex.real_smul, smul_eq_mul] <;> ring }

theorem swQuadraticReal_add (ψ φ : positiveSpinors) :
    swQuadraticReal (ψ + φ) = swQuadraticReal ψ + swQuadraticRealDerivative ψ φ +
      swQuadraticReal φ := by
  change swQuadraticReal (ψ + φ) = swQuadraticReal ψ +
    (swQuadraticReal (ψ + φ) - swQuadraticReal ψ - swQuadraticReal φ) + swQuadraticReal φ
  abel

@[simp] theorem swQuadraticReal_zero : swQuadraticReal 0 = 0 := by
  ext p
  fin_cases p <;> simp [swQuadraticReal]

@[simp] theorem swQuadraticReal_neg (ψ : positiveSpinors) :
    swQuadraticReal (-ψ) = swQuadraticReal ψ := by
  simpa using swQuadraticReal_smul (-1) ψ

/-- The reducible linearization has no quadratic curvature contribution.
This is an actual strict Fréchet derivative, not a formal symbolic derivative. -/
theorem swQuadraticReal_hasStrictFDerivAt_zero :
    HasStrictFDerivAt swQuadraticReal (0 : positiveSpinors →L[ℝ] (Fin 6 → ℝ)) 0 := by
  have h : HasStrictFDerivAt swQuadraticReal (fderiv ℝ swQuadraticReal 0) 0 :=
    (swQuadraticReal_contDiff (n := 1)).hasStrictFDerivAt (by norm_num)
  have hh : HasStrictFDerivAt swQuadraticReal (fderiv ℝ swQuadraticReal 0)
      ((-id) (0 : positiveSpinors)) := by simpa using h
  have hn := hh.comp (0 : positiveSpinors) (hasStrictFDerivAt_id (0 : positiveSpinors)).neg
  have hd : fderiv ℝ swQuadraticReal 0 = -fderiv ℝ swQuadraticReal 0 :=
    h.hasFDerivAt.unique (by simpa [Function.comp_def] using hn.hasFDerivAt)
  have hz : fderiv ℝ swQuadraticReal 0 = 0 := by
    ext ψ p
    have hp := congrArg (fun L : positiveSpinors →L[ℝ] (Fin 6 → ℝ) => L ψ p) hd
    simp only [_root_.neg_apply, Pi.neg_apply] at hp
    change _ = (0 : ℝ)
    linarith
  rwa [hz] at h

/-- The polarized cross term is the genuine strict Fréchet derivative at
every spinor, giving the curvature block of the SW deformation operator. -/
theorem swQuadraticReal_hasStrictFDerivAt (ψ : positiveSpinors) :
    HasStrictFDerivAt swQuadraticReal (swQuadraticRealDerivative ψ) ψ := by
  have ht : HasStrictFDerivAt (fun φ : positiveSpinors => φ - ψ)
      (ContinuousLinearMap.id ℝ positiveSpinors) ψ := by
    simpa using (hasStrictFDerivAt_id ψ).sub_const ψ
  have hq : HasStrictFDerivAt swQuadraticReal (0 : positiveSpinors →L[ℝ] (Fin 6 → ℝ))
      (ψ - ψ) := by simpa using swQuadraticReal_hasStrictFDerivAt_zero
  have h := ((swQuadraticRealDerivative ψ).hasStrictFDerivAt.comp ψ ht).const_add
    (swQuadraticReal ψ) |>.add (hq.comp (f := fun φ : positiveSpinors => φ - ψ) ψ ht)
  have he (φ : positiveSpinors) :
      swQuadraticReal ψ + swQuadraticRealDerivative ψ (φ - ψ) + swQuadraticReal (φ - ψ) =
        swQuadraticReal φ := by
    rw [← swQuadraticReal_add, add_sub_cancel]
  change HasStrictFDerivAt (fun φ : positiveSpinors => swQuadraticReal ψ +
    swQuadraticRealDerivative ψ (φ - ψ) + swQuadraticReal (φ - ψ)) _ ψ at h
  simpa only [ContinuousLinearMap.comp_id, ContinuousLinearMap.zero_comp, add_zero, he] using h

/-- Clifford multiplication by the actual q has the required rank-two
trace-free rank-one value, with all coefficients and signs fixed. -/
theorem swQuadratic_clifford_apply (ψ φ : positiveSpinors) :
    (twoFormClifford (swQuadratic ψ)).toEuclideanLin (φ : SpinorFiber) =
      (swQuadraticEndomorphism ψ φ : SpinorFiber) := by
  obtain ⟨hψ1,hψ2⟩ := (mem_positiveSpinors (ψ : SpinorFiber)).mp ψ.property
  obtain ⟨hφ1,hφ2⟩ := (mem_positiveSpinors (φ : SpinorFiber)).mp φ.property
  rw [swQuadraticEndomorphism_apply, positiveSpinor_norm_sq]
  have hi : inner ℂ ψ φ = inner ℂ (ψ : SpinorFiber) (φ : SpinorFiber) := rfl
  rw [hi]
  ext i
  fin_cases i <;>
    simp [twoFormClifford_eq, swQuadratic, swQuadraticReal, clifford,
      Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_succ,
      PiLp.inner_apply, hψ1, hψ2, hφ1, hφ2, Complex.normSq_apply] <;>
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- The imaginary self-dual quadratic form acts trivially on negative spinors. -/
theorem swQuadratic_clifford_negative (ψ : positiveSpinors) (φ : negativeSpinors) :
    (twoFormClifford (swQuadratic ψ)).toEuclideanLin (φ : SpinorFiber) = 0 := by
  obtain ⟨hφ0,hφ3⟩ := (mem_negativeSpinors (φ : SpinorFiber)).mp φ.property
  ext i
  fin_cases i <;>
    simp [twoFormClifford_eq, swQuadratic, swQuadraticReal, clifford,
      Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_succ,
      hφ0, hφ3]

/-- Intrinsic trace cancellation uses the actual complex rank two. -/
theorem swQuadraticEndomorphism_trace (ψ : positiveSpinors) :
    LinearMap.trace ℂ positiveSpinors (swQuadraticEndomorphism ψ) = 0 := by
  have ht : LinearMap.trace ℂ positiveSpinors
      (InnerProductSpace.rankOne ℂ ψ ψ).toLinearMap = inner ℂ ψ ψ :=
    InnerProductSpace.trace_rankOne (𝕜 := ℂ) ψ ψ
  rw [swQuadraticEndomorphism, map_sub, map_smul, ht, LinearMap.trace_id,
    finrank_positiveSpinors, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  push_cast
  ring

/-- The cubic term which enters the positive Weitzenböck equation. -/
theorem swQuadraticEndomorphism_self (ψ : positiveSpinors) :
    swQuadraticEndomorphism ψ ψ = ((‖ψ‖ ^ 2 : ℝ) / 2 : ℂ) • ψ := by
  rw [swQuadraticEndomorphism_apply, inner_self_eq_norm_sq_to_K]
  rw [← sub_smul]
  congr 1
  simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  ring

/-- The factor one half in the determinant-curvature action gives a positive
quartic potential with coefficient one quarter. -/
theorem swQuadratic_positive_curvature (ψ : positiveSpinors) :
    (1 / 2 : ℂ) •
      (twoFormClifford (swQuadratic ψ)).toEuclideanLin (ψ : SpinorFiber) =
        ((‖ψ‖ ^ 2 : ℝ) / 4 : ℂ) • (ψ : SpinorFiber) := by
  rw [swQuadratic_clifford_apply, swQuadraticEndomorphism_self]
  change (1 / 2 : ℂ) • (((‖ψ‖ ^ 2 : ℝ) / 2 : ℂ) • (ψ : SpinorFiber)) = _
  rw [smul_smul]
  congr 1
  push_cast
  ring

/-- Unitary covariance on the genuine positive fiber. -/
theorem swQuadraticEndomorphism_isometry (U : positiveSpinors ≃ₗᵢ[ℂ] positiveSpinors)
    (ψ φ : positiveSpinors) :
    swQuadraticEndomorphism (U ψ) (U φ) = U (swQuadraticEndomorphism ψ φ) := by
  have hi : inner ℂ (U ψ) (U φ) = inner ℂ ψ φ := by
    rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
    simp only [← U.map_add, ← U.map_sub, ← U.map_smul, U.norm_map]
  simp only [swQuadraticEndomorphism_apply, hi, U.norm_map, map_sub, map_smul]

/-- In particular, the actual Clifford Spin-c group acts equivariantly on the
quadratic Clifford image, not merely on abstract rank-two coordinates. -/
theorem swQuadratic_clifford_spinC (g : CliffordSpinC4) (ψ φ : positiveSpinors) :
    (twoFormClifford (swQuadratic (spinCPositiveEquiv g ψ))).toEuclideanLin
      ((spinCPositiveEquiv g φ : positiveSpinors) : SpinorFiber) =
        ((spinCPositiveEquiv g (swQuadraticEndomorphism ψ φ) : positiveSpinors) :
          SpinorFiber) := by
  rw [swQuadratic_clifford_apply, swQuadraticEndomorphism_isometry]

/-- The image covariance holds on the full actual spinor fiber. Both chiral
blocks are controlled; this is the form needed with Clifford injectivity. -/
theorem swQuadratic_clifford_spinC_full (g : CliffordSpinC4)
    (ψ : positiveSpinors) (φ : SpinorFiber) :
    (twoFormClifford (swQuadratic (spinCPositiveEquiv g ψ))).toEuclideanLin
      (spinCFiberRepresentation g φ) =
        spinCFiberRepresentation g ((twoFormClifford (swQuadratic ψ)).toEuclideanLin φ) := by
  let φp : positiveSpinors := positiveSpinorEquiv (positiveProjection φ)
  let φn : negativeSpinors := negativeSpinorEquiv (negativeProjection φ)
  have hsum : (φp : SpinorFiber) + (φn : SpinorFiber) = φ := chirality_decomposition φ
  have hp :
      (twoFormClifford (swQuadratic (spinCPositiveEquiv g ψ))).toEuclideanLin
        (spinCFiberRepresentation g (φp : SpinorFiber)) =
          spinCFiberRepresentation g ((twoFormClifford (swQuadratic ψ)).toEuclideanLin
            (φp : SpinorFiber)) := by
    rw [swQuadratic_clifford_apply]
    exact swQuadratic_clifford_spinC g ψ φp
  have hn :
      (twoFormClifford (swQuadratic (spinCPositiveEquiv g ψ))).toEuclideanLin
        (spinCFiberRepresentation g (φn : SpinorFiber)) = 0 :=
    swQuadratic_clifford_negative (spinCPositiveEquiv g ψ) (spinCNegativeEquiv g φn)
  rw [← hsum, map_add, map_add, map_add, hp, hn, swQuadratic_clifford_negative,
    map_add, map_zero, add_zero]

/-- Matrix form of full-spinor covariance. -/
theorem swQuadratic_clifford_spinC_matrix (g : CliffordSpinC4) (ψ : positiveSpinors) :
    twoFormClifford (swQuadratic (spinCPositiveEquiv g ψ)) *
      (spinCMatrixRepresentation g : SpinMatrix) =
        (spinCMatrixRepresentation g : SpinMatrix) * twoFormClifford (swQuadratic ψ) := by
  apply (Matrix.toLpLin 2 2).injective
  apply LinearMap.ext
  intro φ
  simpa only [Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    ← spinCFiberRepresentation_apply] using swQuadratic_clifford_spinC_full g ψ φ

/-- Genuine coefficient covariance under the exterior-square action induced
by the actual Clifford spin-c group, with no assumed intertwining field. -/
theorem swQuadratic_spinC (g : CliffordSpinC4) (ψ : positiveSpinors) :
    swQuadratic (spinCPositiveEquiv g ψ) = spinCTwoFormAction g (swQuadratic ψ) := by
  apply twoFormClifford_injective
  have h := swQuadratic_clifford_spinC_matrix g ψ
  rw [spinC_twoFormClifford_covariance] at h
  have hi := congrArg (fun A : SpinMatrix => A * (spinCMatrixRepresentation g⁻¹ : SpinMatrix)) h
  simpa [mul_assoc] using hi

/-- Removing the scalar i gives the genuine real self-dual coefficient action. -/
theorem swQuadraticReal_spinC (g : CliffordSpinC4) (ψ : positiveSpinors) :
    swQuadraticReal (spinCPositiveEquiv g ψ) =
      (exteriorSquare (realEndMatrix (spinCTangentCLM g))).mulVec (swQuadraticReal ψ) := by
  ext p
  have h := congrArg (fun F : Fin 6 → ℂ => (F p).im) (swQuadratic_spinC g ψ)
  simpa [swQuadratic, spinCTwoFormAction, Matrix.mulVec, dotProduct, Complex.mul_im]
    using h

/-- The genuine tangent action has an orthogonal matrix in the shared frame. -/
theorem spinCTangent_matrix_orthogonal (g : CliffordSpinC4) :
    (realEndMatrix (spinCTangentCLM g))ᵀ * realEndMatrix (spinCTangentCLM g) = 1 := by
  ext i j
  have h := (spinCTangentIsometry g).inner_map_map
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [EuclideanSpace.inner_single_left] at h
  simp only [map_one, one_mul, PiLp.single_apply] at h
  change (∑ k, spinCTangentIsometry g (EuclideanSpace.single i 1) k *
    spinCTangentIsometry g (EuclideanSpace.single j 1) k) = if i = j then 1 else 0
  simpa only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,
    star_trivial, mul_comm] using h

section ActualForms
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The genuine tangent action transported through an actual orthonormal frame. -/
def spinCFrameIsometry (e : OrthonormalBasis (Fin 4) ℝ V) (g : CliffordSpinC4) :
    V ≃ₗᵢ[ℝ] V :=
  e.repr.trans ((spinCTangentIsometry g).trans e.repr.symm)

omit [FiniteDimensional ℝ V] in
theorem spinCFrameIsometry_frame (e : OrthonormalBasis (Fin 4) ℝ V)
    (g : CliffordSpinC4) :
    (fun j => spinCFrameIsometry e g (e j)) =
      TwoFormCoordinates4.changeFrame e (realEndMatrix (spinCTangentCLM g)) := by
  ext j
  change e.repr.symm (spinCTangentIsometry g (e.repr (e j))) =
    ∑ i, realEndMatrix (spinCTangentCLM g) i j • e i
  rw [e.repr_self]
  exact (e.sum_repr_symm (spinCTangentIsometry g (EuclideanSpace.single j 1))).symm

/-- Actual real two-form whose coefficients are minus i times q, in a chosen
oriented orthonormal moving frame. -/
def swQuadraticRealForm (e : OrthonormalBasis (Fin 4) ℝ V) (ψ : positiveSpinors) :
    V [⋀^Fin 2]→L[ℝ] ℝ :=
  (TwoFormCoordinates4.coordinatesEquiv e.toBasis).symm (swQuadraticReal ψ)

@[simp] theorem swQuadraticRealForm_coordinates
    (e : OrthonormalBasis (Fin 4) ℝ V) (ψ : positiveSpinors) :
    TwoFormWedge4.coordinates (swQuadraticRealForm e ψ) e = swQuadraticReal ψ := by
  exact (TwoFormCoordinates4.coordinatesEquiv e.toBasis).apply_symm_apply _

/-- Actual imaginary-valued continuous alternating form, not a separate
coefficient-only curvature carrier. -/
def swQuadraticForm (e : OrthonormalBasis (Fin 4) ℝ V) (ψ : positiveSpinors) :
    V [⋀^Fin 2]→L[ℝ] ℂ :=
  (Complex.I • Complex.ofRealCLM).compContinuousAlternatingMap (swQuadraticRealForm e ψ)

theorem swQuadraticForm_apply (e : OrthonormalBasis (Fin 4) ℝ V)
    (ψ : positiveSpinors) (v : Fin 2 → V) :
    swQuadraticForm e ψ v = Complex.I * (swQuadraticRealForm e ψ v : ℂ) := rfl

/-- Real-fiber smoothness transported to the actual alternating form carrier. -/
theorem swQuadraticRealForm_contDiff (e : OrthonormalBasis (Fin 4) ℝ V)
    {n : WithTop ℕ∞} : ContDiff ℝ n (swQuadraticRealForm e) :=
  (TwoFormCoordinates4.coordinatesEquiv e.toBasis).symm.contDiff.comp swQuadraticReal_contDiff

theorem swQuadraticForm_contDiff (e : OrthonormalBasis (Fin 4) ℝ V)
    {n : WithTop ℕ∞} : ContDiff ℝ n (swQuadraticForm e) := by
  exact ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ V ℝ ℂ (Fin 2))
    (Complex.I • Complex.ofRealCLM)).contDiff.comp (swQuadraticRealForm_contDiff e)

theorem swQuadraticRealForm_hasStrictFDerivAt_zero
    (e : OrthonormalBasis (Fin 4) ℝ V) :
    HasStrictFDerivAt (swQuadraticRealForm e)
      (0 : positiveSpinors →L[ℝ] (V [⋀^Fin 2]→L[ℝ] ℝ)) 0 := by
  let L := (TwoFormCoordinates4.coordinatesEquiv e.toBasis).symm.toContinuousLinearMap
  have h := L.hasStrictFDerivAt.comp (0 : positiveSpinors)
    swQuadraticReal_hasStrictFDerivAt_zero
  rw [ContinuousLinearMap.comp_zero] at h
  exact h

/-- Every value lies in iℝ. -/
theorem swQuadraticForm_imaginary (e : OrthonormalBasis (Fin 4) ℝ V)
    (ψ : positiveSpinors) (v : Fin 2 → V) :
    star (swQuadraticForm e ψ v) = -swQuadraticForm e ψ v := by
  simp [swQuadraticForm_apply]

/-- The actual form has exactly the coefficients used by Clifford multiplication. -/
theorem swQuadraticForm_coordinates (e : OrthonormalBasis (Fin 4) ℝ V)
    (ψ : positiveSpinors) (p : Fin 6) :
    swQuadraticForm e ψ ![e (pairFirst p), e (pairSecond p)] = swQuadratic ψ p := by
  rw [swQuadraticForm_apply]
  change Complex.I * ((TwoFormWedge4.coordinates (swQuadraticRealForm e ψ) e p : ℝ) : ℂ) = _
  rw [swQuadraticRealForm_coordinates]
  rfl

/-- The real form is fixed by mathlib's actual Hodge star, transported through
PC/GC's existing musical equivalence. -/
theorem swQuadraticRealForm_hodge (e : OrthonormalBasis (Fin 4) ℝ V)
    (ψ : positiveSpinors) :
    HodgeStar4.hodge e ((exteriorPower.musicalEquiv 2).symm (swQuadraticRealForm e ψ)) =
      (exteriorPower.musicalEquiv 2).symm (swQuadraticRealForm e ψ) := by
  apply (exteriorPower.musicalEquiv 2).injective
  apply (TwoFormCoordinates4.coordinatesEquiv e.toBasis).injective
  change TwoFormWedge4.coordinates
    (exteriorPower.musicalEquiv 2 (HodgeStar4.hodge e
      ((exteriorPower.musicalEquiv 2).symm (swQuadraticRealForm e ψ)))) e = _
  rw [HodgeStar4.coordinates_musical_hodge, ContinuousLinearEquiv.apply_symm_apply,
    swQuadraticRealForm_coordinates, swQuadraticReal_selfDual]
  exact (swQuadraticRealForm_coordinates e ψ).symm

/-- The exterior metric has the SW normalization |q|² = |ψ|⁴/8. Multiplication
by i is isometric on the one-dimensional real coefficient line. -/
theorem swQuadraticRealForm_exterior_norm_sq (e : OrthonormalBasis (Fin 4) ℝ V)
    (ψ : positiveSpinors) :
    ‖(exteriorPower.musicalEquiv 2).symm (swQuadraticRealForm e ψ)‖ ^ 2 = ‖ψ‖ ^ 4 / 8 := by
  rw [TwoFormCoordinates4.exterior_norm_sq e, swQuadraticRealForm_coordinates,
    swQuadraticReal_norm_sq]

/-- Actual-form covariance: pulling the transformed quadratic form back by
the genuine tangent action recovers the original form. This fixes the active
versus moving-frame inverse convention explicitly. -/
theorem swQuadraticRealForm_spinC (e : OrthonormalBasis (Fin 4) ℝ V)
    (g : CliffordSpinC4) (ψ : positiveSpinors) :
    (swQuadraticRealForm e (spinCPositiveEquiv g ψ)).compContinuousLinearMap
      (spinCFrameIsometry e g).toContinuousLinearEquiv.toContinuousLinearMap =
        swQuadraticRealForm e ψ := by
  apply (TwoFormCoordinates4.coordinatesEquiv e.toBasis).injective
  rw [TwoFormCoordinates4.coordinatesEquiv_apply, TwoFormCoordinates4.coordinatesEquiv_apply]
  have hc : TwoFormWedge4.coordinates
      ((swQuadraticRealForm e (spinCPositiveEquiv g ψ)).compContinuousLinearMap
        (spinCFrameIsometry e g).toContinuousLinearEquiv.toContinuousLinearMap) e =
      TwoFormWedge4.coordinates (swQuadraticRealForm e (spinCPositiveEquiv g ψ))
        (fun j => spinCFrameIsometry e g (e j)) := by
    ext p
    change swQuadraticRealForm e (spinCPositiveEquiv g ψ)
      ((spinCFrameIsometry e g) ∘ ![e (pairFirst p), e (pairSecond p)]) =
        swQuadraticRealForm e (spinCPositiveEquiv g ψ)
          ![spinCFrameIsometry e g (e (pairFirst p)), spinCFrameIsometry e g (e (pairSecond p))]
    congr 1
    ext i
    fin_cases i <;> rfl
  change TwoFormWedge4.coordinates _ e = TwoFormWedge4.coordinates _ e
  rw [hc, spinCFrameIsometry_frame, TwoFormCoordinates4.coordinates_changeFrame,
    swQuadraticRealForm_coordinates, swQuadraticRealForm_coordinates,
    swQuadraticReal_spinC, Matrix.mulVec_mulVec,
    exteriorSquare_orthogonal _ (spinCTangent_matrix_orthogonal g), Matrix.one_mulVec]

theorem swQuadraticForm_spinC (e : OrthonormalBasis (Fin 4) ℝ V)
    (g : CliffordSpinC4) (ψ : positiveSpinors) :
    (swQuadraticForm e (spinCPositiveEquiv g ψ)).compContinuousLinearMap
      (spinCFrameIsometry e g).toContinuousLinearEquiv.toContinuousLinearMap =
        swQuadraticForm e ψ := by
  ext v
  have h := congrArg (fun α : V [⋀^Fin 2]→L[ℝ] ℝ => α v)
    (swQuadraticRealForm_spinC e g ψ)
  change Complex.I * (swQuadraticRealForm e (spinCPositiveEquiv g ψ)
    ((spinCFrameIsometry e g) ∘ v) : ℝ) =
      Complex.I * (swQuadraticRealForm e ψ v : ℝ)
  exact congrArg (fun r : ℝ => Complex.I * (r : ℂ)) h

end ActualForms
end
end IndexTheory.Index.Spin4
