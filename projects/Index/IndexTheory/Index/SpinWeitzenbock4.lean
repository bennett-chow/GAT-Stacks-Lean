import IndexTheory.Index.SpinCliffordCompatibility4
import IndexTheory.Index.MetricSignatureCurvature4

/-!
# Local spin curvature contraction and the Dirac square

The finite curvature contraction uses the same algebraic curvature coordinates
as the signature calculation. Their algebraic Bianchi relation cancels the
four-Clifford term; actual Levi-Civita coefficients then identify the remaining
scalar with the genuine metric scalar curvature. Local differential identities
below keep all frame and regularity hypotheses explicit.
-/

namespace IndexTheory.Index.Spin4

noncomputable section
open TwoFormRepresentation4
open IndexTheory.CurvatureCoordinates4 (Coefficients matrix scalar)
open DifferentialGeometry.Geometry.Connection
open scoped Matrix ComplexConjugate

/-- The curvature endomorphism entering the Dirac square, summed over the
six increasing tangent pairs. -/
def diracCurvatureTerm (c : Coefficients) (F : Fin 6 → ℂ) : SpinMatrix :=
  ∑ p, bivector p * spinCurvature (matrix c) F p

set_option maxHeartbeats 2000000 in
/-- Bianchi cancels the degree-four Clifford term, leaving scalar curvature
and half of the determinant curvature. -/
theorem diracCurvatureTerm_eq (c : Coefficients) (F : Fin 6 → ℂ) :
    diracCurvatureTerm c F =
      ((scalar c : ℂ) / 4) • (1 : SpinMatrix) + (1 / 2 : ℂ) • twoFormClifford F := by
  ext i j
  simp only [diracCurvatureTerm, Fin.sum_univ_succ, Matrix.add_apply,
    Matrix.mul_apply, Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [bivector, spinCurvature, twoFormClifford_eq, clifford, matrix, scalar,
      pairFirst, pairSecond, Matrix.one_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- The heat-operator potential convention `D² = -(∇² + E)` is therefore
the negative of the actual curvature term in the Dirac square. -/
theorem diracCurvatureTerm_eq_neg_potential (c : Coefficients) (F : Fin 6 → ℂ) :
    diracCurvatureTerm c F = -diracPotential (scalar c) F := by
  rw [diracCurvatureTerm_eq, diracPotential]
  simp [neg_smul, neg_div, add_comm]

section Metric

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]

/-- The finite contraction specialized to the genuine Levi-Civita curvature.
All algebraic symmetries and the scalar contraction come from the shared
metric curvature producer. -/
theorem diracCurvatureTerm_metric (g : SmoothRiemannianMetric I M) (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (F : Fin 6 → ℂ) :
    diracCurvatureTerm (MetricSignatureCurvature4.coefficients g x e) F =
      ((metricScalarAt g x : ℂ) / 4) • (1 : SpinMatrix) +
        (1 / 2 : ℂ) • twoFormClifford F := by
  rw [diracCurvatureTerm_eq, MetricSignatureCurvature4.scalar_coefficients g x e horth]

end Metric

private theorem clifford_reverse (i j : Fin 4) (hij : i ≠ j) :
    clifford i * clifford j = -(clifford j * clifford i) := by
  apply eq_neg_of_add_eq_zero_left
  simpa [hij] using clifford_anticomm i j

/-- Pure Clifford algebra splits a second-order array into its negative
diagonal trace and its curvature commutators. -/
theorem clifford_double_sum (h : Fin 4 → Fin 4 → SpinorFiber) :
    (∑ i, ∑ j, matrixAction (clifford i)
      (matrixAction (clifford j) (h i j))) =
      -(∑ i, h i i) + ∑ p, matrixAction (bivector p)
        (h (pairFirst p) (pairSecond p) - h (pairSecond p) (pairFirst p)) := by
  have hmul (i j : Fin 4) (ψ : SpinorFiber) :
      matrixAction (clifford i) (matrixAction (clifford j) ψ) =
        matrixAction (clifford i * clifford j) ψ := by
    rw [matrixAction_mul]
    rfl
  simp only [hmul]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp [bivector, pairFirst, pairSecond, clifford_sq,
    clifford_reverse 1 0 (by decide), clifford_reverse 2 0 (by decide),
    clifford_reverse 3 0 (by decide), clifford_reverse 2 1 (by decide),
    clifford_reverse 3 1 (by decide), clifford_reverse 3 2 (by decide),
    map_sub]
  abel

section Local

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Differentiability of a covariant derivative in a variable local direction.
-/
theorem differentiableAt_frameCovDeriv
    {B : V → V →L[ℝ] SpinorFiber →L[ℝ] SpinorFiber}
    {s : V → SpinorFiber} {e : V → V} {x : V}
    (hB : DifferentiableAt ℝ B x) (hs : ContDiffAt ℝ 2 s x)
    (he : DifferentiableAt ℝ e x) :
    DifferentiableAt ℝ (fun y => connectionFormCovDeriv B s (e y) y) x := by
  have hds : DifferentiableAt ℝ (fderiv ℝ s) x :=
    (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact (hds.clm_apply he).add
    ((hB.clm_apply he).clm_apply (hs.differentiableAt (by norm_num)))

/-- A zero first jet of the frame direction removes its derivative from an
iterated covariant derivative. This is an explicit pointwise normal-frame
premise, not an existence assertion about normal frames. -/
theorem fderiv_frameCovDeriv_normal
    {B : V → V →L[ℝ] SpinorFiber →L[ℝ] SpinorFiber}
    {s : V → SpinorFiber} {e : V → V} {x : V}
    (hB : DifferentiableAt ℝ B x) (hs : ContDiffAt ℝ 2 s x)
    (he : DifferentiableAt ℝ e x) (he0 : fderiv ℝ e x = 0) :
    fderiv ℝ (fun y => connectionFormCovDeriv B s (e y) y) x =
      fderiv ℝ (connectionFormCovDeriv B s (e x)) x := by
  have hds : DifferentiableAt ℝ (fderiv ℝ s) x :=
    (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he' : HasFDerivAt e (0 : V →L[ℝ] V) x := by simpa [he0] using he.hasFDerivAt
  have hvar := (hds.hasFDerivAt.clm_apply he').fun_add
    ((hB.hasFDerivAt.clm_apply he').clm_apply (hs.differentiableAt (by norm_num)).hasFDerivAt)
  have hc := (hds.hasFDerivAt.clm_apply (hasFDerivAt_const (e x) x)).fun_add
    ((hB.hasFDerivAt.clm_apply (hasFDerivAt_const (e x) x)).clm_apply
      (hs.differentiableAt (by norm_num)).hasFDerivAt)
  exact hvar.fderiv.trans hc.fderiv.symm

/-- The actual local Dirac square at an explicit normal frame jet. The
connection commutes with the constant Clifford matrices at the point and the
frame directions have zero first derivatives. Central determinant connection
coefficients are allowed. These hypotheses do not assert normal-frame existence.
-/
theorem localFrameDirac_sq_normal
    {B : V → V →L[ℝ] SpinorFiber →L[ℝ] SpinorFiber}
    {s : V → SpinorFiber} {e : V → Fin 4 → V} {x : V}
    (hB : DifferentiableAt ℝ B x) (hs : ContDiffAt ℝ 2 s x)
    (he : ∀ i, DifferentiableAt ℝ (fun y => e y i) x)
    (he0 : ∀ i, fderiv ℝ (fun y => e y i) x = 0)
    (hcommute : ∀ i j ψ, B x (e x i) (matrixAction (clifford j) ψ) =
      matrixAction (clifford j) (B x (e x i) ψ)) :
    localFrameDirac B e (localFrameDirac B e s) x =
      -(∑ i, connectionFormCovDeriv B (connectionFormCovDeriv B s (e x i)) (e x i) x) +
        ∑ p, matrixAction (bivector p)
          (connectionFormCurvature B x (e x (pairFirst p)) (e x (pairSecond p)) (s x)) := by
  have ht (j : Fin 4) : DifferentiableAt ℝ
      (fun y => connectionFormCovDeriv B s (e y j) y) x :=
    differentiableAt_frameCovDeriv hB hs (he j)
  have hct (j : Fin 4) : DifferentiableAt ℝ
      (fun y => matrixAction (clifford j) (connectionFormCovDeriv B s (e y j) y)) x :=
    ((matrixAction (clifford j)).hasFDerivAt.comp x (ht j).hasFDerivAt).differentiableAt
  have hd (X : V) : fderiv ℝ (localFrameDirac B e s) x X =
      ∑ j, matrixAction (clifford j)
        (fderiv ℝ (connectionFormCovDeriv B s (e x j)) x X) := by
    change fderiv ℝ (fun y => ∑ j, matrixAction (clifford j)
      (connectionFormCovDeriv B s (e y j) y)) x X = _
    rw [fderiv_fun_sum (fun j _ => hct j)]
    simp only [sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    have hj := (matrixAction (clifford j)).hasFDerivAt.comp x (ht j).hasFDerivAt
    change fderiv ℝ (matrixAction (clifford j) ∘
      fun y => connectionFormCovDeriv B s (e y j) y) x X = _
    rw [hj.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    rw [fderiv_frameCovDeriv_normal hB hs (he j) (he0 j)]
  have hD : localFrameDirac B e (localFrameDirac B e s) x =
      ∑ i, ∑ j, matrixAction (clifford i) (matrixAction (clifford j)
        (connectionFormCovDeriv B (connectionFormCovDeriv B s (e x j)) (e x i) x)) := by
    change (∑ i, matrixAction (clifford i)
      (connectionFormCovDeriv B (localFrameDirac B e s) (e x i) x)) = _
    simp only [connectionFormCovDeriv, hd, map_sum, map_add,
      localFrameDirac, hcommute, Finset.sum_add_distrib]
  rw [hD, clifford_double_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [connectionFormCovDeriv_commutator hB hs]

/-- The determinant curvature read in the six increasing moving-frame pairs.
It is the actual exterior derivative of the line-connection coefficient. -/
def determinantCurvatureCoordinates (α : V → V →L[ℝ] ℂ)
    (e : V → Fin 4 → V) (x : V) (p : Fin 6) : ℂ :=
  fderiv ℝ α x (e x (pairFirst p)) (e x (pairSecond p)) -
    fderiv ℝ α x (e x (pairSecond p)) (e x (pairFirst p))

/-- At a normal tangent connection jet the determinant connection remains
arbitrary: it acts centrally and so commutes with every Clifford generator. -/
theorem tangentSpinConnection_normal_apply
    {A : V → V →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (α : V → V →L[ℝ] ℂ) {x : V} (hA0 : A x = 0) (X : V) (ψ : SpinorFiber) :
    tangentSpinConnection A α x X ψ = (α x X / 2) • ψ := by
  have hs0 : spinLift (0 : Fin 6 → ℝ) = 0 := map_zero spinLiftCLM
  change matrixAction (spinLift (rotationCoefficients (A x X)) +
    (α x X / 2) • 1) ψ = _
  simp only [hA0, zero_apply, map_zero, hs0, zero_add,
    matrixAction_complex_smul, matrixAction_one]

/-- Local Lichnerowicz identity under explicit normal-frame jets and an
identification of the *derived tangent curvature* with an algebraic curvature
tensor. The normal-frame existence and manifold transport are separate; the
determinant connection is not required to vanish at the point. -/
theorem tangentSpinConnection_diracSquare_normal
    {A : V → V →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    {α : V → V →L[ℝ] ℂ} {s : V → SpinorFiber} {e : V → Fin 4 → V} {x : V}
    (hA : DifferentiableAt ℝ A x) (hα : DifferentiableAt ℝ α x)
    (hs : ContDiffAt ℝ 2 s x)
    (he : ∀ i, DifferentiableAt ℝ (fun y => e y i) x)
    (he0 : ∀ i, fderiv ℝ (fun y => e y i) x = 0) (hA0 : A x = 0)
    (c : Coefficients)
    (hR : ∀ a p, rotationCoefficients (connectionFormCurvatureEnd A x
        (e x (pairFirst p)) (e x (pairSecond p))) a = matrix c a p) :
    localFrameDirac (tangentSpinConnection A α) e
        (localFrameDirac (tangentSpinConnection A α) e s) x =
      -(∑ i, connectionFormCovDeriv (tangentSpinConnection A α)
        (connectionFormCovDeriv (tangentSpinConnection A α) s (e x i)) (e x i) x) +
      matrixAction (-diracPotential (scalar c) (determinantCurvatureCoordinates α e x))
        (s x) := by
  have hω : DifferentiableAt ℝ (rotationConnection A) x :=
    ((hasFDerivAt_const rotationCoefficients x).clm_comp hA.hasFDerivAt).differentiableAt
  have hB : DifferentiableAt ℝ (tangentSpinConnection A α) x :=
    ((hasFDerivAt_const spinCAction x).clm_comp
      (differentiableAt_spinCoefficientForm hω hα).hasFDerivAt).differentiableAt
  have hcomm (i j : Fin 4) (ψ : SpinorFiber) :
      tangentSpinConnection A α x (e x i) (matrixAction (clifford j) ψ) =
        matrixAction (clifford j) (tangentSpinConnection A α x (e x i) ψ) := by
    rw [tangentSpinConnection_normal_apply α hA0,
      tangentSpinConnection_normal_apply α hA0, matrixAction_smul_spinor]
  rw [localFrameDirac_sq_normal hB hs he he0 hcomm]
  congr 1
  have hcurv (p : Fin 6) : connectionFormCurvatureEnd (tangentSpinConnection A α) x
      (e x (pairFirst p)) (e x (pairSecond p)) =
      matrixAction (spinCurvature (matrix c) (determinantCurvatureCoordinates α e x) p) := by
    rw [tangentSpinConnection_curvature hA hα
      (fun Z => by simp [hA0]), funext (fun a => hR a p)]
    simp only [spinCurvature, spinLift, determinantCurvatureCoordinates]
    rw [add_comm]
  calc
    _ = ∑ p, matrixAction (bivector p *
        spinCurvature (matrix c) (determinantCurvatureCoordinates α e x) p) (s x) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← connectionFormCurvatureEnd_apply, hcurv, matrixAction_mul]
      rfl
    _ = matrixAction (diracCurvatureTerm c (determinantCurvatureCoordinates α e x))
        (s x) := by
      change (∑ p, matrixActionCLM _ (s x)) =
        matrixActionCLM (∑ p, _) (s x)
      rw [map_sum]
      simp
    _ = _ := by rw [diracCurvatureTerm_eq_neg_potential]

end Local

end
end IndexTheory.Index.Spin4
