import IndexTheory.Index.SpinLocalDirac4

/-!
# The local Dirac square from Cartan's structural equations

These calculations use variable moving-frame directions. The tangent
connection enters the covariant Hessian, and its torsion-free first structural
equation cancels the frame bracket. This avoids selecting normal frame jets.
The connection and curvature are the existing actual local `d+A` operators.
-/

namespace IndexTheory.Index

noncomputable section
open DifferentialGeometry.Geometry.Connection

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Differentiating a local covariant derivative in a varying direction adds
the covariant derivative in the derivative of that direction. -/
theorem fderiv_connectionFormCovDeriv_variable
    {B : V → V →L[ℝ] W →L[ℝ] W} {s : V → W} {Y : V → V} {x : V}
    (hB : DifferentiableAt ℝ B x) (hs : ContDiffAt ℝ 2 s x)
    (hY : DifferentiableAt ℝ Y x) (X : V) :
    fderiv ℝ (fun y => connectionFormCovDeriv B s (Y y) y) x X =
      fderiv ℝ (connectionFormCovDeriv B s (Y x)) x X +
        connectionFormCovDeriv B s (fderiv ℝ Y x X) x := by
  have hds : DifferentiableAt ℝ (fderiv ℝ s) x :=
    (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hvar := (hds.hasFDerivAt.clm_apply hY.hasFDerivAt).fun_add
    ((hB.hasFDerivAt.clm_apply hY.hasFDerivAt).clm_apply
      (hs.differentiableAt (by norm_num)).hasFDerivAt)
  have hc := (hds.hasFDerivAt.clm_apply (hasFDerivAt_const (Y x) x)).fun_add
    ((hB.hasFDerivAt.clm_apply (hasFDerivAt_const (Y x) x)).clm_apply
      (hs.differentiableAt (by norm_num)).hasFDerivAt)
  rw [show (fun y => connectionFormCovDeriv B s (Y y) y) =
    (fun y => fderiv ℝ s y (Y y) + B y (Y y) (s y)) from rfl, hvar.fderiv]
  rw [show connectionFormCovDeriv B s (Y x) =
    (fun y => fderiv ℝ s y (Y x) + B y (Y x) (s y)) from rfl, hc.fderiv]
  simp only [connectionFormCovDeriv, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero]
  abel

/-- The actual curvature commutator for variable directions includes their
coordinate Lie bracket. No torsion or metric condition is used here. -/
theorem connectionFormCovDeriv_variable_commutator
    {B : V → V →L[ℝ] W →L[ℝ] W} {s : V → W} {X Y : V → V} {x : V}
    (hB : DifferentiableAt ℝ B x) (hs : ContDiffAt ℝ 2 s x)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    connectionFormCovDeriv B (fun y => connectionFormCovDeriv B s (Y y) y) (X x) x -
      connectionFormCovDeriv B (fun y => connectionFormCovDeriv B s (X y) y) (Y x) x =
        connectionFormCurvature B x (X x) (Y x) (s x) +
          connectionFormCovDeriv B s (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) x := by
  have hc := connectionFormCovDeriv_commutator hB hs (X x) (Y x)
  simp only [connectionFormCovDeriv] at hc ⊢
  rw [show (fun y => fderiv ℝ s y (Y y) + B y (Y y) (s y)) =
    (fun y => connectionFormCovDeriv B s (Y y) y) from rfl,
    show (fun y => fderiv ℝ s y (X y) + B y (X y) (s y)) =
    (fun y => connectionFormCovDeriv B s (X y) y) from rfl,
    fderiv_connectionFormCovDeriv_variable hB hs hY,
    fderiv_connectionFormCovDeriv_variable hB hs hX]
  simp only [connectionFormCovDeriv, map_sub, sub_apply]
  rw [← hc]
  abel

/-- The existing local covariant derivative is continuous-linear in its
direction, with no section differentiability needed for this bundling. -/
def connectionFormCovDerivLinear (B : V → V →L[ℝ] W →L[ℝ] W)
    (s : V → W) (x : V) : V →L[ℝ] W :=
  fderiv ℝ s x + (B x).flip (s x)

@[simp] theorem connectionFormCovDerivLinear_apply
    (B : V → V →L[ℝ] W →L[ℝ] W) (s : V → W) (x X : V) :
    connectionFormCovDerivLinear B s x X = connectionFormCovDeriv B s X x := rfl

namespace Spin4

open TwoFormRepresentation4
open IndexTheory.CurvatureCoordinates4 (Coefficients matrix scalar)

theorem cliffordAction_single (i : Fin 4) :
    cliffordAction (EuclideanSpace.single i 1) = matrixAction (clifford i) := by
  change matrixAction (symbol (EuclideanSpace.single i 1)) = _
  congr 1
  simpa using representation_basis i

theorem cliffordAction_coordinates (v : EuclideanSpace ℝ (Fin 4)) (ψ : SpinorFiber) :
    cliffordAction v ψ = ∑ i, v i • matrixAction (clifford i) ψ := by
  change matrixAction (symbolComplex (fun i => (v i : ℂ))) ψ = _
  rw [matrixAction_symbolComplex]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

/-- Differentiating the Clifford contraction introduces exactly the tangent
connection correction in the covariant Hessian. Skewness is essential here.
-/
theorem spinCAction_frameContraction
    {T : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hT : T ∈ skewAdjoint.submodule ℝ _) (z : ℂ) (s : Fin 4 → SpinorFiber) :
    spinCAction (rotationCoefficients T, z) (∑ j, matrixAction (clifford j) (s j)) =
      ∑ j, matrixAction (clifford j)
        (spinCAction (rotationCoefficients T, z) (s j) -
          ∑ k, realEndMatrix T k j • s k) := by
  have hj (j : Fin 4) :
      spinCAction (rotationCoefficients T, z) (matrixAction (clifford j) (s j)) =
        matrixAction (clifford j) (spinCAction (rotationCoefficients T, z) (s j)) +
          ∑ k, realEndMatrix T k j • matrixAction (clifford k) (s j) := by
    have h := congrArg (fun L : SpinorFiber →L[ℝ] SpinorFiber => L (s j))
      (spinCAction_cliffordAction hT z (EuclideanSpace.single j 1))
    rw [cliffordAction_single] at h
    simp only [sub_apply, ContinuousLinearMap.comp_apply, cliffordAction_coordinates] at h
    change _ - _ = ∑ k, realEndMatrix T k j • matrixAction (clifford k) (s j) at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have hc : (∑ j, ∑ k, realEndMatrix T k j • matrixAction (clifford k) (s j)) =
      -(∑ j, ∑ k, realEndMatrix T k j • matrixAction (clifford j) (s k)) := by
    calc
      _ = ∑ j, ∑ k, realEndMatrix T j k • matrixAction (clifford j) (s k) :=
        Finset.sum_comm
      _ = _ := ?_
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [realEndMatrix_skew hT k j, neg_smul]
  simp only [map_sum, hj, Finset.sum_add_distrib, map_sub, map_smul,
    Finset.sum_sub_distrib]
  rw [hc]
  abel

/-- Covariant differentiation along a possibly varying moving-frame vector.
-/
def frameDerivative (B : V → V →L[ℝ] SpinorFiber →L[ℝ] SpinorFiber)
    (e : V → Fin 4 → V) (s : V → SpinorFiber) (i : Fin 4) (x : V) : SpinorFiber :=
  connectionFormCovDeriv B s (e x i) x

/-- Tangent covariant derivative of the `j`th frame vector along the `i`th,
expressed using the actual column connection coefficients. -/
def frameTangentDerivative
    (A : V → V →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (e : V → Fin 4 → V) (x : V) (i j : Fin 4) : V :=
  ∑ k, realEndMatrix (A x (e x i)) k j • e x k

/-- Cartan's torsion-free first structural equation in a coordinate domain.
The later geometric adapter supplies this equation from Levi-Civita torsion.
-/
def CartanTorsionFreeAt
    (A : V → V →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (e : V → Fin 4 → V) (x : V) : Prop :=
  ∀ i j, fderiv ℝ (fun y => e y j) x (e x i) -
    fderiv ℝ (fun y => e y i) x (e x j) =
      frameTangentDerivative A e x i j - frameTangentDerivative A e x j i

/-- The covariant Hessian corrects the second frame derivative by the
covariant derivative of the tangent frame itself. -/
def frameHessian
    (A : V → V →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (B : V → V →L[ℝ] SpinorFiber →L[ℝ] SpinorFiber)
    (e : V → Fin 4 → V) (s : V → SpinorFiber) (x : V) (i j : Fin 4) : SpinorFiber :=
  frameDerivative B e (frameDerivative B e s j) i x -
    connectionFormCovDeriv B s (frameTangentDerivative A e x i j) x

/-- Negative frame trace of the actual covariant Hessian. It becomes the
geometric connection Laplacian when the supplied frame is orthonormal. -/
def frameConnectionLaplacian
    (A : V → V →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (B : V → V →L[ℝ] SpinorFiber →L[ℝ] SpinorFiber)
    (e : V → Fin 4 → V) (s : V → SpinorFiber) (x : V) : SpinorFiber :=
  -(∑ i, frameHessian A B e s x i i)

theorem frameHessian_antisymm
    {A : V → V →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    {B : V → V →L[ℝ] SpinorFiber →L[ℝ] SpinorFiber}
    {e : V → Fin 4 → V} {s : V → SpinorFiber} {x : V}
    (hB : DifferentiableAt ℝ B x) (hs : ContDiffAt ℝ 2 s x)
    (he : ∀ i, DifferentiableAt ℝ (fun y => e y i) x)
    (htorsion : CartanTorsionFreeAt A e x) (i j : Fin 4) :
    frameHessian A B e s x i j - frameHessian A B e s x j i =
      connectionFormCurvature B x (e x i) (e x j) (s x) := by
  have h := connectionFormCovDeriv_variable_commutator hB hs (he i) (he j)
  rw [htorsion i j] at h
  have hlin : connectionFormCovDeriv B s
      (frameTangentDerivative A e x i j - frameTangentDerivative A e x j i) x =
      connectionFormCovDeriv B s (frameTangentDerivative A e x i j) x -
        connectionFormCovDeriv B s (frameTangentDerivative A e x j i) x :=
    map_sub (connectionFormCovDerivLinear B s x) _ _
  rw [hlin] at h
  change frameDerivative B e (frameDerivative B e s j) i x -
    frameDerivative B e (frameDerivative B e s i) j x = _ at h
  rw [frameHessian, frameHessian, eq_sub_of_add_eq h.symm]
  abel

theorem differentiableAt_tangentSpinConnection
    {A : V → V →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    {α : V → V →L[ℝ] ℂ} {x : V}
    (hA : DifferentiableAt ℝ A x) (hα : DifferentiableAt ℝ α x) :
    DifferentiableAt ℝ (tangentSpinConnection A α) x := by
  have hω : DifferentiableAt ℝ (rotationConnection A) x :=
    ((hasFDerivAt_const rotationCoefficients x).clm_comp hA.hasFDerivAt).differentiableAt
  exact ((hasFDerivAt_const spinCAction x).clm_comp
    (differentiableAt_spinCoefficientForm hω hα).hasFDerivAt).differentiableAt

theorem fderiv_localFrameDirac
    {B : V → V →L[ℝ] SpinorFiber →L[ℝ] SpinorFiber}
    {s : V → SpinorFiber} {e : V → Fin 4 → V} {x : V}
    (hB : DifferentiableAt ℝ B x) (hs : ContDiffAt ℝ 2 s x)
    (he : ∀ i, DifferentiableAt ℝ (fun y => e y i) x) (X : V) :
    fderiv ℝ (localFrameDirac B e s) x X =
      ∑ j, matrixAction (clifford j) (fderiv ℝ (frameDerivative B e s j) x X) := by
  have ht (j : Fin 4) : DifferentiableAt ℝ (frameDerivative B e s j) x :=
    differentiableAt_frameCovDeriv hB hs (he j)
  have hct (j : Fin 4) := (matrixAction (clifford j)).hasFDerivAt.comp x (ht j).hasFDerivAt
  change fderiv ℝ (fun y => ∑ j,
    (matrixAction (clifford j) ∘ frameDerivative B e s j) y) x X = _
  rw [fderiv_fun_sum (u := Finset.univ) (fun j _ => (hct j).differentiableAt)]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  change fderiv ℝ (matrixAction (clifford j) ∘ frameDerivative B e s j) x X = _
  rw [(hct j).fderiv]
  rfl

theorem covDeriv_frameTangentDerivative
    (A : V → V →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    (B : V → V →L[ℝ] SpinorFiber →L[ℝ] SpinorFiber)
    (e : V → Fin 4 → V) (s : V → SpinorFiber) (x : V) (i j : Fin 4) :
    connectionFormCovDeriv B s (frameTangentDerivative A e x i j) x =
      ∑ k, realEndMatrix (A x (e x i)) k j • frameDerivative B e s k x := by
  change connectionFormCovDerivLinear B s x (∑ k, _) = _
  rw [map_sum]
  simp only [map_smul, connectionFormCovDerivLinear_apply, frameDerivative]

/-- The full local Dirac square is the Clifford contraction of the actual
covariant Hessian. Metric skewness supplies the frame correction, without
assuming a normal frame or normal gauge. -/
theorem localFrameDirac_sq_hessian
    {A : V → V →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    {α : V → V →L[ℝ] ℂ} {s : V → SpinorFiber} {e : V → Fin 4 → V} {x : V}
    (hA : DifferentiableAt ℝ A x) (hα : DifferentiableAt ℝ α x)
    (hs : ContDiffAt ℝ 2 s x)
    (he : ∀ i, DifferentiableAt ℝ (fun y => e y i) x)
    (hskew : ∀ Z, A x Z ∈ skewAdjoint.submodule ℝ _) :
    localFrameDirac (tangentSpinConnection A α) e
        (localFrameDirac (tangentSpinConnection A α) e s) x =
      ∑ i, ∑ j, matrixAction (clifford i) (matrixAction (clifford j)
        (frameHessian A (tangentSpinConnection A α) e s x i j)) := by
  let B := tangentSpinConnection A α
  have hB := differentiableAt_tangentSpinConnection hA hα
  change (∑ i, matrixAction (clifford i)
    (connectionFormCovDeriv B (localFrameDirac B e s) (e x i) x)) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [connectionFormCovDeriv, fderiv_localFrameDirac hB hs he]
  have hc := spinCAction_frameContraction (hskew (e x i)) (α x (e x i))
    (fun j => frameDerivative B e s j x)
  change B x (e x i) (localFrameDirac B e s x) =
    ∑ j, matrixAction (clifford j) (B x (e x i) (frameDerivative B e s j x) -
      ∑ k, realEndMatrix (A x (e x i)) k j • frameDerivative B e s k x) at hc
  rw [hc, ← Finset.sum_add_distrib, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← map_add]
  congr 2
  rw [frameHessian, covDeriv_frameTangentDerivative]
  change _ = (fderiv ℝ (frameDerivative B e s j) x (e x i) +
    B x (e x i) (frameDerivative B e s j x)) - _
  abel

/-- Cartan's first equation and the derived curvature commutator give the
Dirac square in a variable metric moving frame, with no normal-jet premises.
-/
theorem localFrameDirac_sq_cartan
    {A : V → V →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    {α : V → V →L[ℝ] ℂ} {s : V → SpinorFiber} {e : V → Fin 4 → V} {x : V}
    (hA : DifferentiableAt ℝ A x) (hα : DifferentiableAt ℝ α x)
    (hs : ContDiffAt ℝ 2 s x)
    (he : ∀ i, DifferentiableAt ℝ (fun y => e y i) x)
    (hskew : ∀ Z, A x Z ∈ skewAdjoint.submodule ℝ _)
    (htorsion : CartanTorsionFreeAt A e x) :
    localFrameDirac (tangentSpinConnection A α) e
        (localFrameDirac (tangentSpinConnection A α) e s) x =
      frameConnectionLaplacian A (tangentSpinConnection A α) e s x +
        ∑ p, matrixAction (bivector p) (connectionFormCurvature
          (tangentSpinConnection A α) x (e x (pairFirst p)) (e x (pairSecond p)) (s x)) := by
  rw [localFrameDirac_sq_hessian hA hα hs he hskew, clifford_double_sum]
  simp only [frameHessian_antisymm (differentiableAt_tangentSpinConnection hA hα)
    hs he htorsion, frameConnectionLaplacian]

/-- Contract the actual derived spin curvature after identifying the tangent
curvature's six by six coefficients. Determinant curvature is computed from
the connection one-form, and the Bianchi relation is supplied by `c`. -/
theorem tangentSpinConnection_curvature_contraction
    {A : V → V →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    {α : V → V →L[ℝ] ℂ} {e : V → Fin 4 → V} {x : V}
    (hA : DifferentiableAt ℝ A x) (hα : DifferentiableAt ℝ α x)
    (hskew : ∀ Z, A x Z ∈ skewAdjoint.submodule ℝ _)
    (c : Coefficients)
    (hR : ∀ a p, rotationCoefficients (connectionFormCurvatureEnd A x
        (e x (pairFirst p)) (e x (pairSecond p))) a = matrix c a p)
    (ψ : SpinorFiber) :
    (∑ p, matrixAction (bivector p) (connectionFormCurvature
      (tangentSpinConnection A α) x (e x (pairFirst p)) (e x (pairSecond p)) ψ)) =
      matrixAction (-diracPotential (scalar c) (determinantCurvatureCoordinates α e x)) ψ := by
  have hcurv (p : Fin 6) : connectionFormCurvatureEnd (tangentSpinConnection A α) x
      (e x (pairFirst p)) (e x (pairSecond p)) =
      matrixAction (spinCurvature (matrix c) (determinantCurvatureCoordinates α e x) p) := by
    rw [tangentSpinConnection_curvature hA hα hskew, funext (fun a => hR a p)]
    simp only [spinCurvature, spinLift, determinantCurvatureCoordinates]
    rw [add_comm]
  calc
    _ = ∑ p, matrixAction (bivector p *
        spinCurvature (matrix c) (determinantCurvatureCoordinates α e x) p) ψ := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← connectionFormCurvatureEnd_apply, hcurv, matrixAction_mul]
      rfl
    _ = matrixAction (diracCurvatureTerm c (determinantCurvatureCoordinates α e x)) ψ := by
      change (∑ p, matrixActionCLM _ ψ) = matrixActionCLM (∑ p, _) ψ
      rw [map_sum]
      simp
    _ = _ := by rw [diracCurvatureTerm_eq_neg_potential]

/-- Full local Lichnerowicz formula from Cartan's torsion-free equation,
metric connection coefficients, and identified algebraic tangent curvature.
Unlike the earlier normal-jet theorem, neither the frame derivatives nor
the connection coefficients are assumed to vanish. Geometric frame and
curvature producers remain explicit inputs. -/
theorem tangentSpinConnection_diracSquare_cartan
    {A : V → V →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    {α : V → V →L[ℝ] ℂ} {s : V → SpinorFiber} {e : V → Fin 4 → V} {x : V}
    (hA : DifferentiableAt ℝ A x) (hα : DifferentiableAt ℝ α x)
    (hs : ContDiffAt ℝ 2 s x)
    (he : ∀ i, DifferentiableAt ℝ (fun y => e y i) x)
    (hskew : ∀ Z, A x Z ∈ skewAdjoint.submodule ℝ _)
    (htorsion : CartanTorsionFreeAt A e x)
    (c : Coefficients)
    (hR : ∀ a p, rotationCoefficients (connectionFormCurvatureEnd A x
        (e x (pairFirst p)) (e x (pairSecond p))) a = matrix c a p) :
    localFrameDirac (tangentSpinConnection A α) e
        (localFrameDirac (tangentSpinConnection A α) e s) x =
      frameConnectionLaplacian A (tangentSpinConnection A α) e s x +
        matrixAction (-diracPotential (scalar c) (determinantCurvatureCoordinates α e x))
          (s x) := by
  rw [localFrameDirac_sq_cartan hA hα hs he hskew htorsion,
    tangentSpinConnection_curvature_contraction hA hα hskew c hR]

end Spin4
end
end IndexTheory.Index
