import IndexTheory.Index.SpinConnection4

/-!
# Clifford compatibility of the derived local spin connection

The Clifford action and spin connection are the actual local operators on
Euclidean fibers. Differentiating a variable Clifford product proves its
connection product rule. The determinant connection acts centrally and its
change has the expected factor `1/2`.
-/

namespace IndexTheory.Index.Spin4

noncomputable section
open TwoFormRepresentation4
open DifferentialGeometry.Geometry.Connection
open scoped Matrix ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Clifford multiplication as a continuous real-linear function of a real
tangent vector, acting on the actual Hermitian spinor model. -/
def cliffordAction : EuclideanSpace ℝ (Fin 4) →L[ℝ]
    (SpinorFiber →L[ℝ] SpinorFiber) :=
  matrixActionCLM.comp symbol.toContinuousLinearMap

@[simp] theorem cliffordAction_apply (v : EuclideanSpace ℝ (Fin 4))
    (ψ : SpinorFiber) : cliffordAction v ψ = fiberSymbol v ψ := by
  exact congrArg (fun L : Module.End ℂ SpinorFiber => L ψ) (fiberSymbol_eq v).symm

set_option maxHeartbeats 1000000 in
/-- The Lie representation intertwines the original tangent representation
with Clifford multiplication, including the central determinant summand. -/
theorem spinCMatrix_symbol_commutator (u : SpinCCoefficients)
    (v : EuclideanSpace ℝ (Fin 4)) :
    spinCMatrix u * symbol v - symbol v * spinCMatrix u =
      symbol ((skewMatrix u.1).toEuclideanLin v) := by
  rw [show (skewMatrix u.1).toEuclideanLin v =
    WithLp.toLp 2 ((skewMatrix u.1).mulVec v.ofLp) from
      Matrix.toLpLin_apply 2 2 _ _]
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [spinCMatrix, spinLift, twoFormClifford_eq, symbol, symbolComplex,
      clifford, skewMatrix,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.one_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- The infinitesimal spin action is compatible with the actual tangent
endomorphism whenever that endomorphism is skew-adjoint. -/
theorem spinCAction_cliffordAction
    {T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hT : T ∈ skewAdjoint.submodule ℝ _) (z : ℂ)
    (v : EuclideanSpace ℝ (Fin 4)) :
    (spinCAction (rotationCoefficients T, z)).comp (cliffordAction v) -
      (cliffordAction v).comp (spinCAction (rotationCoefficients T, z)) =
        cliffordAction (T v) := by
  have h := congrArg matrixAction
    (spinCMatrix_symbol_commutator (rotationCoefficients T, z) v)
  have hsub (A B : SpinMatrix) : matrixAction (A - B) = matrixAction A - matrixAction B :=
    map_sub matrixActionCLM A B
  rw [hsub, matrixAction_mul, matrixAction_mul,
    skewMatrix_rotationCoefficients hT, realEndMatrix_toEuclideanLin] at h
  exact h

theorem fderiv_cliffordProduct
    {v : V → EuclideanSpace ℝ (Fin 4)} {s : V → SpinorFiber} {x : V}
    (hv : DifferentiableAt ℝ v x) (hs : DifferentiableAt ℝ s x) (X : V) :
    fderiv ℝ (fun y => cliffordAction (v y) (s y)) x X =
      cliffordAction (fderiv ℝ v x X) (s x) + cliffordAction (v x) (fderiv ℝ s x X) := by
  have h := (cliffordAction.hasFDerivAt.comp x hv.hasFDerivAt).clm_apply hs.hasFDerivAt
  change fderiv ℝ (fun y => (cliffordAction ∘ v) y (s y)) x X = _
  rw [h.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  exact add_comm _ _

/-- Clifford compatibility for actual variable tangent and spinor sections.
Both derivatives are the upstream local `d+A` construction. -/
theorem tangentSpinConnection_clifford_compatible
    (A : V → V →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (α : V → V →L[ℝ] ℂ)
    {v : V → EuclideanSpace ℝ (Fin 4)} {s : V → SpinorFiber} {x : V}
    (hv : DifferentiableAt ℝ v x) (hs : DifferentiableAt ℝ s x)
    (X : V) (hskew : A x X ∈ skewAdjoint.submodule ℝ _) :
    connectionFormCovDeriv (tangentSpinConnection A α)
      (fun y => cliffordAction (v y) (s y)) X x =
      cliffordAction (connectionFormCovDeriv A v X x) (s x) +
        cliffordAction (v x) (connectionFormCovDeriv (tangentSpinConnection A α) s X x) := by
  simp only [connectionFormCovDeriv, fderiv_cliffordProduct hv hs, map_add, add_apply]
  have h := congrArg (fun L : SpinorFiber →L[ℝ] SpinorFiber => L (s x))
    (spinCAction_cliffordAction hskew (α x X) (v x))
  change (spinCAction (rotationCoefficients (A x X), α x X))
      (cliffordAction (v x) (s x)) -
      cliffordAction (v x) (spinCAction (rotationCoefficients (A x X), α x X) (s x)) =
        cliffordAction (A x X (v x)) (s x) at h
  change _ + (spinCAction (rotationCoefficients (A x X), α x X))
      (cliffordAction (v x) (s x)) = _ +
      (cliffordAction (v x) (fderiv ℝ s x X) +
        cliffordAction (v x) (spinCAction (rotationCoefficients (A x X), α x X) (s x)))
  rw [sub_eq_iff_eq_add.mp h]
  abel

theorem matrixAction_complex_smul (z : ℂ) (A : SpinMatrix) (ψ : SpinorFiber) :
    matrixAction (z • A) ψ = z • matrixAction A ψ := by
  change (Matrix.toEuclideanLin (z • A)) ψ = _
  rw [map_smul]
  rfl

theorem matrixAction_smul_spinor (A : SpinMatrix) (z : ℂ) (ψ : SpinorFiber) :
    matrixAction A (z • ψ) = z • matrixAction A ψ :=
  map_smul A.toEuclideanLin z ψ

theorem matrixAction_one (ψ : SpinorFiber) : matrixAction 1 ψ = ψ := by
  simp [matrixAction, Matrix.toEuclideanLin]

theorem matrixAction_symbolComplex (v : Fin 4 → ℂ) (ψ : SpinorFiber) :
    matrixAction (symbolComplex v) ψ = ∑ i, v i • matrixAction (clifford i) ψ := by
  change (Matrix.toEuclideanLin (∑ i, v i • clifford i)) ψ = _
  rw [map_sum]
  simp [LinearMap.sum_apply]

/-- Changing only the determinant connection adds half its change to the
spinor connection. No reality assumption is required for this identity. -/
theorem spinConnection_add_determinant
    (ω : V → V →L[ℝ] (Fin 6 → ℝ)) (α β : V → V →L[ℝ] ℂ)
    (x X : V) (ψ : SpinorFiber) :
    spinConnection (spinCoefficientForm ω (α + β)) x X ψ =
      spinConnection (spinCoefficientForm ω α) x X ψ + (β x X / 2) • ψ := by
  change matrixAction (spinLift (ω x X) + ((α x X + β x X) / 2) • 1) ψ =
    matrixAction (spinLift (ω x X) + (α x X / 2) • 1) ψ + _
  rw [add_div, add_smul, ← add_assoc, matrixAction_add, add_apply,
    matrixAction_complex_smul, matrixAction_one]

theorem connectionFormCovDeriv_add_determinant
    (ω : V → V →L[ℝ] (Fin 6 → ℝ)) (α β : V → V →L[ℝ] ℂ)
    (s : V → SpinorFiber) (x X : V) :
    connectionFormCovDeriv (spinConnection (spinCoefficientForm ω (α + β))) s X x =
      connectionFormCovDeriv (spinConnection (spinCoefficientForm ω α)) s X x +
        (β x X / 2) • s x := by
  simp only [connectionFormCovDeriv, spinConnection_add_determinant]
  abel

/-- The local moving-frame Dirac expression. The four Clifford matrices are
constant in the spinor frame, while `e` gives the tangent directions in the
base chart. Arbitrary `e` defines this expression; identifying it with a
geometric Dirac operator additionally requires an orthonormal frame producer.
No global operator or spinor bundle is defined here. -/
def localFrameDirac (B : V → V →L[ℝ] SpinorFiber →L[ℝ] SpinorFiber)
    (e : V → Fin 4 → V) (s : V → SpinorFiber) (x : V) : SpinorFiber :=
  ∑ i, matrixAction (clifford i) (connectionFormCovDeriv B s (e x i) x)

/-- The Clifford covector term is read in the same moving frame as the
operator. The determinant perturbation has exactly the coefficient `1/2`.
-/
theorem localFrameDirac_add_determinant
    (ω : V → V →L[ℝ] (Fin 6 → ℝ)) (α β : V → V →L[ℝ] ℂ)
    (e : V → Fin 4 → V) (s : V → SpinorFiber) (x : V) :
    localFrameDirac (spinConnection (spinCoefficientForm ω (α + β))) e s x =
      localFrameDirac (spinConnection (spinCoefficientForm ω α)) e s x +
        (1 / 2 : ℂ) • matrixAction (symbolComplex (fun i => β x (e x i))) (s x) := by
  simp only [localFrameDirac, connectionFormCovDeriv_add_determinant,
    map_add, matrixAction_smul_spinor, Finset.sum_add_distrib]
  congr 1
  rw [matrixAction_symbolComplex, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul]
  congr 1
  ring

end
end IndexTheory.Index.Spin4
