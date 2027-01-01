import Continuation.DiracNativeCurvature.ParallelCurvature
import Smoothability.Topology.TangentSpinorCurvatureEndomorphism
import Smoothability.Topology.TangentSpinConnectionComplex
import Continuation.SpinCCompatibility.Donor.ComplexSmoothSections
import Smoothability.Topology.TangentSpinConnectionHermitian
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-! Skew-Hermitian compatibility of the original pointwise spin curvature. -/
noncomputable section
open Bundle
open scoped Manifold ContDiff Matrix
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)
private local instance spinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance spinorSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance spinorFinite (x : M) : FiniteDimensional ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℝ S)
private local instance spinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance spinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance spinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
private local instance smoothConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
  s.spinConnection_contMDiff

private local instance spinorComplexSMul (x : M) : ContinuousSMul ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℂ S)
private local instance spinorComplexBundle : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle

/-- The original spin curvature is skew-Hermitian for the original native bundle form. -/
theorem spinConnection_curvatureTensor_hermitian (x : M)
    (u v : TangentSpace I x) (z w : s.spinorCore.Fiber x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    s.spinorHermitianFiber x (s.spinConnection.curvatureTensor x u v z) w +
      s.spinorHermitianFiber x z (s.spinConnection.curvatureTensor x u v w) = 0 := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  dsimp only
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I F u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I F v
  obtain ⟨ψ, hψ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I S z
  obtain ⟨φ, hφ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I S w
  have hpair (ψ φ : ∀ y, s.spinorCore.Fiber y)
      (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y)))
      (hφ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (φ y))) :=
    s.contMDiff_spinorHermitianFiber ψ φ hψ hφ
  have hpar (ψ φ : ∀ y, s.spinorCore.Fiber y)
      (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y)))
      (hφ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (φ y)))
      (y : M) (a : TangentSpace I y) :
      mvfderiv I (fun y => s.spinorHermitianFiber y (ψ y) (φ y)) y a =
        s.spinorHermitianFiber y (s.spinConnection ψ y a) (φ y) +
          s.spinorHermitianFiber y (ψ y) (s.spinConnection φ y a) :=
    s.spinConnection_hermitian y ψ φ
      ((hψ y).mdifferentiableAt (by simp)) ((hφ y).mdifferentiableAt (by simp)) a
  have hsecond (B : ∀ y, TangentSpace I y)
      (hB : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
        (fun y => (⟨y, B y⟩ : Bundle.TotalSpace F (TangentSpace I : M → Type))))
      (a : TangentSpace I x) :
      mvfderiv I (fun y => mvfderiv I
        (fun q => s.spinorHermitianFiber q (ψ q) (φ q)) y (B y)) x a =
      (s.spinorHermitianFiber x
          (s.spinConnection (fun y => s.spinConnection ψ y (B y)) x a) (φ x) +
        s.spinorHermitianFiber x (s.spinConnection ψ x (B x)) (s.spinConnection φ x a)) +
      (s.spinorHermitianFiber x (s.spinConnection ψ x a) (s.spinConnection φ x (B x)) +
        s.spinorHermitianFiber x (ψ x)
          (s.spinConnection (fun y => s.spinConnection φ y (B y)) x a)) := by
    have hBψ := s.spinConnection.contMDiff_apply hB hψ
    have hBφ := s.spinConnection.contMDiff_apply hB hφ
    have heq : (fun y => mvfderiv I
        (fun q => s.spinorHermitianFiber q (ψ q) (φ q)) y (B y)) =
        (fun y => s.spinorHermitianFiber y (s.spinConnection ψ y (B y)) (φ y)) +
          fun y => s.spinorHermitianFiber y (ψ y) (s.spinConnection φ y (B y)) :=
      funext fun y => hpar ψ φ hψ hφ y (B y)
    rw [heq, mvfderiv_add
      (((hpair _ _ hBψ hφ) x).mdifferentiableAt (by simp))
      (((hpair _ _ hψ hBφ) x).mdifferentiableAt (by simp)),
      add_apply, hpar _ _ hBψ hφ, hpar _ _ hψ hBφ]
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by simp)
  have hcomm := mvfderiv_mlieBracket
    ((hpair ψ φ hψ hφ) x) (by simp)
    ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))
  rw [hpar ψ φ hψ hφ, hsecond Y hY, hsecond X hX] at hcomm
  rw [CovariantDerivative.curvatureTensor_apply s.spinConnection x hX hY hψ,
    CovariantDerivative.curvatureTensor_apply s.spinConnection x hX hY hφ]
  simp only [CovariantDerivative.curvatureOperator_apply, map_sub, LinearMap.sub_apply]
  linear_combination -hcomm

end Smoothability.TangentSpinLift
