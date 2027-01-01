import IndexTheory.Index.SpinConnection4
import IndexTheory.Index.SpinCBundleCore4
import IndexTheory.SpinCIndex.GradedRadialCoefficient
import IndexTheory.SpinCIndex.FiberTraceBound

/-! Original complex spinor endomorphisms for the graded coefficient calculus.
The local radial frame and operator comparison remain geometric obligations. -/

noncomputable section
open ContinuousLinearMap IndexTheory.Index.Spin4

namespace IndexTheory.SpinCIndex.ProGradedCoefficientConsumer

/-- The same original four-dimensional complex spinor fiber, with its operator norm. -/
abbrev OriginalFiberEnd := SpinorFiber →L[ℂ] SpinorFiber

-- Select the same operator-norm structures through the normed algebra, so
-- the Fréchet and radial-integral signatures agree without expensive unfolding.
local instance : NormedAddCommGroup OriginalFiberEnd :=
  @NonUnitalNormedRing.toNormedAddCommGroup OriginalFiberEnd
    (inferInstance : NonUnitalNormedRing OriginalFiberEnd)
local instance : NormedSpace ℝ OriginalFiberEnd := NormedAlgebra.toNormedSpace OriginalFiberEnd

/-- Real part of the original complex supertrace, preserving original chirality. -/
def originalFiberRealSupertrace : OriginalFiberEnd →L[ℝ] ℝ :=
  Complex.reCLM.comp ((finiteComplexTrace.comp
    (ContinuousLinearMap.compL ℂ SpinorFiber SpinorFiber SpinorFiber
      (LinearMap.toContinuousLinearMap fiberChirality))).restrictScalars ℝ)

/-- This continuous functional agrees with the original Pro supertrace. -/
theorem originalFiberRealSupertrace_apply (T : OriginalFiberEnd) :
    originalFiberRealSupertrace T = (IndexTheory.Index.Spin4.fiberSupertrace T.toLinearMap).re := rfl

/-- The matrix comparison retains the original matrix action and its complex trace. -/
theorem originalFiberRealSupertrace_matrix (A : SpinMatrix) :
    originalFiberRealSupertrace A.toEuclideanLin.toContinuousLinearMap = (supertrace A).re := by
  rw [originalFiberRealSupertrace_apply, LinearMap.coe_toContinuousLinearMap, fiberSupertrace_matrix]

/-- The original positive and negative ranks cancel on the identity. -/
theorem originalFiberRealSupertrace_one : originalFiberRealSupertrace 1 = 0 := by
  have h := originalFiberRealSupertrace_matrix (1 : SpinMatrix)
  have he : LinearMap.toContinuousLinearMap (1 : SpinMatrix).toEuclideanLin =
      (1 : OriginalFiberEnd) := by ext v; simp
  simpa only [he, supertrace_one, Complex.zero_re] using h

/-- The original infinitesimal spin-c action has zero trace as required of a field. -/
theorem originalFiberRealSupertrace_spinCMatrix (u : SpinCCoefficients) :
    originalFiberRealSupertrace (spinCMatrix u).toEuclideanLin.toContinuousLinearMap = 0 := by
  rw [originalFiberRealSupertrace_matrix]
  simp [spinCMatrix, spinLift]

/-- The original determinant half-curvature potential is trace-free. -/
theorem originalFiberRealSupertrace_diracPotential (s : ℝ) (F : Fin 6 → ℂ) :
    originalFiberRealSupertrace (diracPotential s F).toEuclideanLin.toContinuousLinearMap = 0 := by
  rw [originalFiberRealSupertrace_matrix, supertrace_diracPotential, Complex.zero_re]

/-- The product of the same original matrix actions retains its complex supertrace. -/
theorem originalFiberRealSupertrace_matrix_mul (A B : SpinMatrix) :
    originalFiberRealSupertrace
      (A.toEuclideanLin.toContinuousLinearMap * B.toEuclideanLin.toContinuousLinearMap) =
      (supertrace (A * B)).re := by
  have hm : A.toEuclideanLin.toContinuousLinearMap * B.toEuclideanLin.toContinuousLinearMap =
      (A * B).toEuclideanLin.toContinuousLinearMap := by
    ext v
    simp [Matrix.toLpLin_mul_same]
  rw [hm, originalFiberRealSupertrace_matrix]

/-- The full radial-coefficient calculus elaborates on the original complex
spinor endomorphisms and original chirality. The displayed local geometric
identities remain inputs, including agreement with the genuine recursion. -/
theorem originalSecondRadialTrace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Fin 4 → Fin 4 → E → ℝ) (Γ : Fin 4 → Fin 4 → Fin 4 → E → ℝ)
    (a : Fin 4 → E → OriginalFiberEnd) (e : Fin 4 → E)
    (Ω : Fin 4 → Fin 4 → OriginalFiberEnd)
    (ρ : E → ℝ) (V : E → OriginalFiberEnd) (U1 : E → OriginalFiberEnd) (U2 : OriginalFiberEnd)
    {U : Set E} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (h0 : (0 : E) ∈ U)
    (hg : ∀ i j, ContDiffOn ℝ 2 (g i j) U) (ha : ∀ i, ContDiffOn ℝ 2 (a i) U)
    (hΓ : ∀ i j k, ContinuousOn (Γ i j k) U) (hV : ContinuousOn V U)
    (hρ : ContDiffOn ℝ 2 ρ U) (hρnz : ∀ y ∈ U, ρ y ≠ 0) (hρ0 : ρ 0 = 1)
    (hg0 : ∀ i j, g i j 0 = if i = j then 1 else 0)
    (hΓ0 : ∀ i j k, Γ i j k 0 = 0) (ha0 : ∀ i, a i 0 = 0)
    (hjet : ∀ k i, fderiv ℝ (a i) 0 (e k) = (1 / 2 : ℝ) • Ω k i)
    (hΩ : ∀ i, Ω i i = 0)
    (hτa : ∀ i y, y ∈ U → originalFiberRealSupertrace (a i y) = 0)
    (hτV : ∀ y ∈ U, originalFiberRealSupertrace (V y) = 0)
    (hU1 : ContDiffAt ℝ 2 U1 0)
    (hrec : ∀ y ∈ U, U1 y = ρ y • DifferentialGeometry.Integral.radialIntegral 0
      (fun z => (ρ z)⁻¹ •
        (coordinateConnectionLaplacian g Γ a e (fun w => ρ w • 1) z +
          V z * (ρ z • 1))) y)
    (htwo : U2 = (1 / 2 : ℝ) •
      (coordinateConnectionLaplacian g Γ a e U1 0 + V 0 * U1 0)) :
    originalFiberRealSupertrace U2 =
      (1 / 2 : ℝ) * originalFiberRealSupertrace (V 0 * V 0) +
      (1 / 12 : ℝ) * ∑ k, ∑ i, originalFiberRealSupertrace (Ω k i * Ω k i) := by
  refine trace_second_radial_transport (E := E) (A := OriginalFiberEnd) (ι := Fin 4)
    originalFiberRealSupertrace g Γ a e Ω ρ V U1 U2
    hU hstar h0 hg ha hΓ hV hρ hρnz hρ0 hg0 hΓ0 ha0 hjet hΩ
    originalFiberRealSupertrace_one hτa hτV hU1 ?_ ?_
  · intro y hy
    with_reducible exact hrec y hy
  · with_reducible exact htwo

#check @OriginalFiberEnd
#print axioms OriginalFiberEnd
#check @originalFiberRealSupertrace
#print axioms originalFiberRealSupertrace
#check @originalFiberRealSupertrace_apply
#print axioms originalFiberRealSupertrace_apply
#check @originalFiberRealSupertrace_matrix
#print axioms originalFiberRealSupertrace_matrix
#check @originalFiberRealSupertrace_one
#print axioms originalFiberRealSupertrace_one
#check @originalFiberRealSupertrace_spinCMatrix
#print axioms originalFiberRealSupertrace_spinCMatrix

#check @originalFiberRealSupertrace_diracPotential
#print axioms originalFiberRealSupertrace_diracPotential
#check @originalFiberRealSupertrace_matrix_mul
#print axioms originalFiberRealSupertrace_matrix_mul
#check @originalSecondRadialTrace
#print axioms originalSecondRadialTrace

end IndexTheory.SpinCIndex.ProGradedCoefficientConsumer
