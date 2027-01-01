import IndexTheory.Index.SpinorFibers4
import IndexTheory.Index.MetricFrameAdapter
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The local spin connection and its derived Cartan curvature

The column connection convention is `d + ω`. The infinitesimal spin lift
and half of the determinant connection act on the actual Hermitian spinor
fiber. Curvature is computed by differentiating this local connection; no
global spin-c bundle or lifting of transition functions is assumed.
-/

namespace IndexTheory.Index.Spin4

noncomputable section
open scoped Matrix ComplexConjugate
open DifferentialGeometry.Geometry.Connection
open TwoFormRepresentation4

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Matrix action on the underlying real normed spinor fiber. The action itself
is complex-linear; restriction of scalars permits real base differentiation. -/
def matrixAction (A : SpinMatrix) : SpinorFiber →L[ℝ] SpinorFiber :=
  (A.toEuclideanLin.restrictScalars ℝ).toContinuousLinearMap

@[simp] theorem matrixAction_apply (A : SpinMatrix) (ψ : SpinorFiber) :
    matrixAction A ψ = A.toEuclideanLin ψ := rfl

@[simp] theorem matrixAction_add (A B : SpinMatrix) :
    matrixAction (A + B) = matrixAction A + matrixAction B := by
  ext ψ
  simp [matrixAction]

@[simp] theorem matrixAction_smul (r : ℝ) (A : SpinMatrix) :
    matrixAction (r • A) = r • matrixAction A := by
  ext ψ
  simp [matrixAction, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.smul_mulVec]

@[simp] theorem matrixAction_mul (A B : SpinMatrix) :
    matrixAction (A * B) = (matrixAction A).comp (matrixAction B) := by
  ext ψ
  simp [Matrix.toLpLin_mul_same]

/-- The matrix action is continuous and real-linear in its matrix. -/
def matrixActionCLM : SpinMatrix →L[ℝ] (SpinorFiber →L[ℝ] SpinorFiber) :=
  LinearMap.toContinuousLinearMap
    { toFun := matrixAction
      map_add' := matrixAction_add
      map_smul' := matrixAction_smul }

/-- The infinitesimal spin lift as a continuous real-linear map. -/
def spinLiftCLM : (Fin 6 → ℝ) →L[ℝ] SpinMatrix :=
  LinearMap.toContinuousLinearMap
    { toFun := spinLift
      map_add' := by
        intro v w
        simp [spinLift, twoFormClifford, add_smul, Finset.sum_add_distrib, smul_add]
      map_smul' := by
        intro r v
        simp only [spinLift, twoFormClifford_eq, Pi.smul_apply, smul_eq_mul,
          Complex.ofReal_mul, mul_smul]
        simp only [← smul_assoc]
        ext i j
        simp [Matrix.smul_apply]
        ring }

/-- Spin-c Lie algebra coordinates: six real rotation coefficients and one
complex determinant-line coefficient. -/
abbrev SpinCCoefficients := (Fin 6 → ℝ) × ℂ

/-- Infinitesimal spin-c action, with the determinant-line factor `1/2`. -/
def spinCMatrix (u : SpinCCoefficients) : SpinMatrix :=
  spinLift u.1 + (u.2 / 2) • (1 : SpinMatrix)

def spinCMatrixCLM : SpinCCoefficients →L[ℝ] SpinMatrix :=
  LinearMap.toContinuousLinearMap
    { toFun := spinCMatrix
      map_add' := by
        intro u v
        change spinLiftCLM (u.1 + v.1) + ((u.2 + v.2) / 2) • (1 : SpinMatrix) = _
        simp only [map_add, add_div, add_smul, spinCMatrix]
        change spinLift u.1 + spinLift v.1 +
          ((u.2 / 2) • 1 + (v.2 / 2) • 1) = _
        abel
      map_smul' := by
        intro r u
        change spinLiftCLM (r • u.1) + ((r • u.2) / 2) • (1 : SpinMatrix) = _
        simp only [map_smul, spinCMatrix]
        change r • spinLift u.1 + ((r • u.2) / 2) • (1 : SpinMatrix) = _
        rw [smul_add]
        congr 1
        rw [← smul_assoc]
        congr 1
        simp [mul_div_assoc] }

/-- Continuous real-linear infinitesimal action on the actual spinor fiber. -/
def spinCAction : SpinCCoefficients →L[ℝ] (SpinorFiber →L[ℝ] SpinorFiber) :=
  matrixActionCLM.comp spinCMatrixCLM

@[simp] theorem spinCAction_eq (u : SpinCCoefficients) :
    spinCAction u = matrixAction (spinCMatrix u) := rfl

/-- The determinant summand is central in the spin-c Lie algebra. -/
def spinCBracket (u v : SpinCCoefficients) : SpinCCoefficients :=
  (skewBracket u.1 v.1, 0)

theorem spinCMatrix_lie (u v : SpinCCoefficients) :
    spinCMatrix (spinCBracket u v) =
      spinCMatrix u * spinCMatrix v - spinCMatrix v * spinCMatrix u := by
  simp only [spinCMatrix, spinCBracket, spinLift_lie, zero_div, zero_smul,
    add_zero, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, smul_add, smul_smul]
  rw [mul_comm (u.2 / 2) (v.2 / 2)]
  abel

theorem spinCAction_lie (u v : SpinCCoefficients) :
    spinCAction (spinCBracket u v) =
      (spinCAction u).comp (spinCAction v) -
      (spinCAction v).comp (spinCAction u) := by
  simp only [spinCAction_eq, spinCMatrix_lie]
  change matrixActionCLM (_ - _) = _
  rw [map_sub]
  exact congrArg₂ (fun A B : SpinorFiber →L[ℝ] SpinorFiber => A - B)
    (matrixAction_mul _ _) (matrixAction_mul _ _)

/-- The actual local connection one-form on the spinor fiber. -/
def spinConnection (a : V → V →L[ℝ] SpinCCoefficients) (x : V) :
    V →L[ℝ] SpinorFiber →L[ℝ] SpinorFiber :=
  spinCAction.comp (a x)

theorem fderiv_spinConnection {a : V → V →L[ℝ] SpinCCoefficients} {x : V}
    (ha : DifferentiableAt ℝ a x) (X Y : V) :
    fderiv ℝ (spinConnection a) x X Y = spinCAction (fderiv ℝ a x X Y) := by
  have h := (hasFDerivAt_const spinCAction x).clm_comp ha.hasFDerivAt
  rw [show spinConnection a = (fun y => spinCAction.comp (a y)) from rfl,
    h.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, zero_apply, map_zero, add_zero]

/-- Cartan curvature in rotation and determinant coefficients. -/
def spinCoefficientCurvature (a : V → V →L[ℝ] SpinCCoefficients)
    (x X Y : V) : SpinCCoefficients :=
  fderiv ℝ a x X Y - fderiv ℝ a x Y X + spinCBracket (a x X) (a x Y)

/-- Curvature of `d + spinLift(ω) + A/2` is derived from the derivative and
commutator of that connection. The central term therefore contributes `dA/2`.
-/
theorem spinConnection_curvature {a : V → V →L[ℝ] SpinCCoefficients} {x : V}
    (ha : DifferentiableAt ℝ a x) (X Y : V) :
    connectionFormCurvatureEnd (spinConnection a) x X Y =
      spinCAction (spinCoefficientCurvature a x X Y) := by
  rw [connectionFormCurvatureEnd, fderiv_spinConnection ha,
    fderiv_spinConnection ha, spinCoefficientCurvature, map_add, map_sub,
    spinCAction_lie]
  change _ = _ + ((spinConnection a x X).comp (spinConnection a x Y) -
    (spinConnection a x Y).comp (spinConnection a x X))
  abel

/-- Explicit rotation and determinant terms of the derived curvature. -/
theorem spinConnection_curvature_explicit
    {a : V → V →L[ℝ] SpinCCoefficients} {x : V}
    (ha : DifferentiableAt ℝ a x) (X Y : V) :
    connectionFormCurvatureEnd (spinConnection a) x X Y =
      matrixAction (spinLift ((fderiv ℝ a x X Y).1 - (fderiv ℝ a x Y X).1 +
        skewBracket (a x X).1 (a x Y).1) +
        (((fderiv ℝ a x X Y).2 - (fderiv ℝ a x Y X).2) / 2) • (1 : SpinMatrix)) := by
  rw [spinConnection_curvature ha, spinCAction_eq]
  simp only [spinCMatrix, spinCoefficientCurvature, spinCBracket,
    Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, add_zero]

/-- Unitary determinant coefficients make the infinitesimal spin-c action
skew-Hermitian. This condition is not required for the curvature identity. -/
theorem spinCMatrix_conjTranspose (u : SpinCCoefficients) (hu : star u.2 = -u.2) :
    (spinCMatrix u)ᴴ = -spinCMatrix u := by
  simp [spinCMatrix, Matrix.conjTranspose_add, spinLift_conjTranspose,
    Matrix.conjTranspose_smul, hu, neg_div, neg_smul, add_comm]

theorem spinCAction_inner (u : SpinCCoefficients) (hu : star u.2 = -u.2)
    (ψ φ : SpinorFiber) :
    inner ℂ (spinCAction u ψ) φ + inner ℂ ψ (spinCAction u φ) = 0 := by
  have hadj : (spinCMatrix u).toEuclideanLin.adjoint =
      -(spinCMatrix u).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      spinCMatrix_conjTranspose u hu, map_neg]
  change inner ℂ ((spinCMatrix u).toEuclideanLin ψ) φ +
    inner ℂ ψ ((spinCMatrix u).toEuclideanLin φ) = 0
  rw [← LinearMap.adjoint_inner_left, hadj]
  simp

/-- The covariant derivative on sections is the existing upstream `d+A`. -/
def spinCovariantDerivative (a : V → V →L[ℝ] SpinCCoefficients)
    (s : V → SpinorFiber) (X x : V) : SpinorFiber :=
  connectionFormCovDeriv (spinConnection a) s X x

/-- The local connection obeys the Hermitian metric product rule whenever its
determinant-line coefficient is imaginary-valued. -/
theorem spinCovariantDerivative_metric
    (a : V → V →L[ℝ] SpinCCoefficients) {s t : V → SpinorFiber} {x : V}
    (hs : DifferentiableAt ℝ s x) (ht : DifferentiableAt ℝ t x) (X : V)
    (ha : star (a x X).2 = -(a x X).2) :
    fderiv ℝ (fun y => inner ℂ (s y) (t y)) x X =
      inner ℂ (spinCovariantDerivative a s X x) (t x) +
      inner ℂ (s x) (spinCovariantDerivative a t X x) := by
  rw [fderiv_inner_apply ℂ hs ht]
  simp only [spinCovariantDerivative, connectionFormCovDeriv, spinConnection,
    ContinuousLinearMap.comp_apply, inner_add_left, inner_add_right]
  have h := spinCAction_inner (a x X) ha (s x) (t x)
  linear_combination -h

theorem spinCovariantDerivative_commutator
    {a : V → V →L[ℝ] SpinCCoefficients} {s : V → SpinorFiber} {x : V}
    (ha : DifferentiableAt ℝ a x) (hs : ContDiffAt ℝ 2 s x) (X Y : V) :
    spinCovariantDerivative a (spinCovariantDerivative a s Y) X x -
      spinCovariantDerivative a (spinCovariantDerivative a s X) Y x =
        spinCAction (spinCoefficientCurvature a x X Y) (s x) := by
  have hA : DifferentiableAt ℝ (spinConnection a) x :=
    ((hasFDerivAt_const spinCAction x).clm_comp ha.hasFDerivAt).differentiableAt
  change connectionFormCovDeriv (spinConnection a)
    (connectionFormCovDeriv (spinConnection a) s Y) X x -
    connectionFormCovDeriv (spinConnection a)
    (connectionFormCovDeriv (spinConnection a) s X) Y x = _
  rw [connectionFormCovDeriv_commutator hA hs]
  exact congrArg (fun T : SpinorFiber →L[ℝ] SpinorFiber => T (s x))
    (spinConnection_curvature ha X Y)

/-- Actual matrix entries of an endomorphism in the standard orthonormal
four-frame. -/
def realEndMatrix (T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => T (EuclideanSpace.single j 1) i

def realEndMatrixCLM :
    (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) →L[ℝ]
      Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := realEndMatrix
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

/-- The six independent real coefficients in a metric column connection. -/
def rotationCoefficients :
    (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) →L[ℝ] (Fin 6 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T p => realEndMatrix T (pairFirst p) (pairSecond p)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

theorem realEndMatrix_skew
    {T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hT : T ∈ skewAdjoint.submodule ℝ _) (i j : Fin 4) :
    realEndMatrix T j i = -realEndMatrix T i j := by
  change star T = -T at hT
  have h := T.adjoint_inner_left (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)
  rw [← ContinuousLinearMap.star_eq_adjoint, hT] at h
  simpa [realEndMatrix, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right] using h.symm

/-- Extracting the six coefficients loses no information for an actual
skew-adjoint tangent endomorphism. -/
theorem skewMatrix_rotationCoefficients
    {T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hT : T ∈ skewAdjoint.submodule ℝ _) :
    skewMatrix (rotationCoefficients T) = realEndMatrix T :=
  skewMatrix_entries _ (realEndMatrix_skew hT)

theorem realEndMatrix_toEuclideanLin
    (T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :
    (realEndMatrix T).toEuclideanLin = T.toLinearMap := by
  apply (PiLp.basisFun 2 ℝ (Fin 4)).ext
  intro i
  ext j
  simp [realEndMatrix, Matrix.toLpLin_apply, PiLp.basisFun_apply,
    EuclideanSpace.single]

theorem realEndMatrix_comp
    (T S : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :
    realEndMatrix (T.comp S) = realEndMatrix T * realEndMatrix S := by
  apply (Matrix.toLpLinAlgEquiv 2).injective
  change (realEndMatrix (T.comp S)).toEuclideanLin =
    (realEndMatrix T * realEndMatrix S).toEuclideanLin
  rw [Matrix.toLpLin_mul_same, realEndMatrix_toEuclideanLin,
    realEndMatrix_toEuclideanLin, realEndMatrix_toEuclideanLin]
  rfl

theorem rotationCoefficients_commutator
    {T S : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hT : T ∈ skewAdjoint.submodule ℝ _) (hS : S ∈ skewAdjoint.submodule ℝ _) :
    rotationCoefficients (T.comp S - S.comp T) =
      skewBracket (rotationCoefficients T) (rotationCoefficients S) := by
  ext p
  change realEndMatrixCLM (T.comp S - S.comp T) (pairFirst p) (pairSecond p) = _
  rw [map_sub]
  change (realEndMatrix (T.comp S) - realEndMatrix (S.comp T))
    (pairFirst p) (pairSecond p) = _
  rw [realEndMatrix_comp, realEndMatrix_comp, skewBracket,
    skewMatrix_rotationCoefficients hT, skewMatrix_rotationCoefficients hS]

/-- Rotation one-form extracted from an actual tangent connection one-form. -/
def rotationConnection
    (A : V → V →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (x : V) : V →L[ℝ] (Fin 6 → ℝ) :=
  rotationCoefficients.comp (A x)

theorem fderiv_rotationConnection
    {A : V → V →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    {x : V} (hA : DifferentiableAt ℝ A x) (X Y : V) :
    fderiv ℝ (rotationConnection A) x X Y =
      rotationCoefficients (fderiv ℝ A x X Y) := by
  have h := (hasFDerivAt_const rotationCoefficients x).clm_comp hA.hasFDerivAt
  rw [show rotationConnection A =
    (fun y => rotationCoefficients.comp (A y)) from rfl, h.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, zero_apply, map_zero, add_zero]

/-- The extracted `dω + ω∧ω` is the actual tangent curvature, not an
independently supplied matrix. -/
theorem rotationConnection_curvature
    {A : V → V →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    {x : V} (hA : DifferentiableAt ℝ A x)
    (hskew : ∀ Z, A x Z ∈ skewAdjoint.submodule ℝ _) (X Y : V) :
    fderiv ℝ (rotationConnection A) x X Y -
      fderiv ℝ (rotationConnection A) x Y X +
      skewBracket (rotationConnection A x X) (rotationConnection A x Y) =
        rotationCoefficients (connectionFormCurvatureEnd A x X Y) := by
  rw [fderiv_rotationConnection hA, fderiv_rotationConnection hA,
    connectionFormCurvatureEnd]
  have he : fderiv ℝ A x X Y - fderiv ℝ A x Y X +
      (A x X).comp (A x Y) - (A x Y).comp (A x X) =
      (fderiv ℝ A x X Y - fderiv ℝ A x Y X) +
        ((A x X).comp (A x Y) - (A x Y).comp (A x X)) := by abel
  rw [he, map_add, map_sub, rotationCoefficients_commutator (hskew X) (hskew Y)]
  rfl

/-- Pair the rotation and determinant one-forms, preserving their actual
continuous-linear dependence on a tangent vector. -/
def spinCoefficientForm (ω : V → V →L[ℝ] (Fin 6 → ℝ))
    (α : V → V →L[ℝ] ℂ) (x : V) : V →L[ℝ] SpinCCoefficients :=
  (ω x).prod (α x)

private def joinSpinForms :
    ((V →L[ℝ] (Fin 6 → ℝ)) × (V →L[ℝ] ℂ)) →L[ℝ] (V →L[ℝ] SpinCCoefficients) :=
  (ContinuousLinearMap.prodₗᵢ ℝ).toContinuousLinearEquiv.toContinuousLinearMap

theorem differentiableAt_spinCoefficientForm
    {ω : V → V →L[ℝ] (Fin 6 → ℝ)} {α : V → V →L[ℝ] ℂ} {x : V}
    (hω : DifferentiableAt ℝ ω x) (hα : DifferentiableAt ℝ α x) :
    DifferentiableAt ℝ (spinCoefficientForm ω α) x :=
  (joinSpinForms.hasFDerivAt.comp x (hω.hasFDerivAt.prodMk hα.hasFDerivAt)).differentiableAt

theorem fderiv_spinCoefficientForm
    {ω : V → V →L[ℝ] (Fin 6 → ℝ)} {α : V → V →L[ℝ] ℂ} {x : V}
    (hω : DifferentiableAt ℝ ω x) (hα : DifferentiableAt ℝ α x) (X Y : V) :
    fderiv ℝ (spinCoefficientForm ω α) x X Y =
      (fderiv ℝ ω x X Y, fderiv ℝ α x X Y) := by
  have h := joinSpinForms.hasFDerivAt.comp x (hω.hasFDerivAt.prodMk hα.hasFDerivAt)
  change fderiv ℝ (joinSpinForms ∘ fun y => (ω y, α y)) x X Y = _
  rw [h.fderiv]
  rfl

/-- Spin connection built from an actual real metric tangent connection and
a determinant-line one-form. -/
def tangentSpinConnection
    (A : V → V →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (α : V → V →L[ℝ] ℂ) : V → V →L[ℝ] SpinorFiber →L[ℝ] SpinorFiber :=
  spinConnection (spinCoefficientForm (rotationConnection A) α)

/-- The usual local spin-c curvature formula, now derived from the actual
tangent connection curvature and the derivative of the determinant one-form.
-/
theorem tangentSpinConnection_curvature
    {A : V → V →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    {α : V → V →L[ℝ] ℂ} {x : V}
    (hA : DifferentiableAt ℝ A x) (hα : DifferentiableAt ℝ α x)
    (hskew : ∀ Z, A x Z ∈ skewAdjoint.submodule ℝ _) (X Y : V) :
    connectionFormCurvatureEnd (tangentSpinConnection A α) x X Y =
      matrixAction (spinLift (rotationCoefficients (connectionFormCurvatureEnd A x X Y)) +
        ((fderiv ℝ α x X Y - fderiv ℝ α x Y X) / 2) • (1 : SpinMatrix)) := by
  have hω : DifferentiableAt ℝ (rotationConnection A) x :=
    ((hasFDerivAt_const rotationCoefficients x).clm_comp hA.hasFDerivAt).differentiableAt
  rw [tangentSpinConnection,
    spinConnection_curvature_explicit (differentiableAt_spinCoefficientForm hω hα),
    fderiv_spinCoefficientForm hω hα, fderiv_spinCoefficientForm hω hα]
  change matrixAction (spinLift (fderiv ℝ (rotationConnection A) x X Y -
    fderiv ℝ (rotationConnection A) x Y X +
    skewBracket (rotationConnection A x X) (rotationConnection A x Y)) + _) = _
  rw [rotationConnection_curvature hA hskew]

section MovingFrame

open Bundle
open scoped Manifold ContDiff

variable [FiniteDimensional ℝ V]
  {C : V → Type*}
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) C)]
  [∀ x, NormedAddCommGroup (C x)] [∀ x, InnerProductSpace ℝ (C x)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) C]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) C]
  [ContMDiffVectorBundle ∞ (EuclideanSpace ℝ (Fin 4)) C 𝓘(ℝ, V)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, V) ∞ (EuclideanSpace ℝ (Fin 4)) C]

/-- The local spin connection induced by an actual connection in an
orthonormal moving frame and by the determinant-line connection one-form. -/
def modelSpinConnection
    (cov : CovariantDerivative 𝓘(ℝ, V) (EuclideanSpace ℝ (Fin 4)) C)
    (q : ∀ x, C x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (α : V → V →L[ℝ] ℂ) : V → V →L[ℝ] SpinorFiber →L[ℝ] SpinorFiber :=
  tangentSpinConnection (modelCartanFrameConnection cov q) α

/-- Actual metric compatibility supplies skewness, and actual smoothness
supplies the derivative. Only the determinant one-form is additional data. -/
theorem modelSpinConnection_curvature
    (cov : CovariantDerivative 𝓘(ℝ, V) (EuclideanSpace ℝ (Fin 4)) C)
    (hcov : cov.ContMDiffCovariantDerivative ∞) (hmetric : cov.IsMetricCompatible)
    (q : ∀ x, C x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hq : ∀ u : EuclideanSpace ℝ (Fin 4),
      ContMDiff 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞
        (fun y => (⟨y, (q y).symm u⟩ : TotalSpace (EuclideanSpace ℝ (Fin 4)) C)))
    {α : V → V →L[ℝ] ℂ} {x : V} (hα : DifferentiableAt ℝ α x) (X Y : V) :
    connectionFormCurvatureEnd (modelSpinConnection cov q α) x X Y =
      matrixAction (spinLift (rotationCoefficients
        (connectionFormCurvatureEnd (modelCartanFrameConnection cov q) x X Y)) +
        ((fderiv ℝ α x X Y - fderiv ℝ α x Y X) / 2) • (1 : SpinMatrix)) := by
  apply tangentSpinConnection_curvature
    ((contDiff_modelCartanFrameConnection cov hcov q hq).differentiable
      (by simp)).differentiableAt hα
  intro Z
  exact cartanFrameConnection_mem_skewAdjoint hmetric q
    (fun u => (hq u x).of_le (by simp))
    ((DifferentialGeometry.tangentSpaceModelContinuousLinearEquiv
      (I := 𝓘(ℝ, V)) x).symm Z)

end MovingFrame

end
end IndexTheory.Index.Spin4
