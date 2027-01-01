import Continuation.DiracNativeCurvature.ParallelCurvature
import Smoothability.Topology.TangentSpinorCurvatureEndomorphism
import Smoothability.Topology.TangentSpinConnectionComplex
import Continuation.SpinCCompatibility.Donor.ComplexSmoothSections
import Smoothability.Topology.TangentSpinConnectionQuaternionic

/-! Quaternionic compatibility of the original pointwise spin curvature. -/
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

/-- The original parallel quaternionic symmetry commutes with the original spin curvature. -/
theorem spinConnection_curvatureTensor_quaternionic (x : M)
    (u v : TangentSpace I x) (z : s.spinorCore.Fiber x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    s.spinConnection.curvatureTensor x u v (s.spinorQuaternionicFiber x z) =
      s.spinorQuaternionicFiber x (s.spinConnection.curvatureTensor x u v z) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let P : ∀ y, s.spinorCore.Fiber y →L[ℝ] s.spinorCore.Fiber y :=
    fun _ => PositiveCliffordQuaternionic.quaternionicRealContinuousLinearMap
  have hP : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] S)) ∞
      (fun y => TotalSpace.mk' (S →L[ℝ] S) y (P y)) := by
    apply (TauCeti.Manifold.contMDiff_hom_iff (I := I) (F := S) (G := S)
      (V := s.spinorCore.Fiber) (W := s.spinorCore.Fiber) P).mpr
    intro ψ hψ
    exact s.contMDiff_spinorQuaternionic.comp hψ
  exact s.spinConnection.curvatureTensor_commutes_of_parallel P hP
    (fun ψ hψ y a => s.spinConnection_quaternionic y ψ
      ((hψ y).mdifferentiableAt (by simp)) a) x u v z

end Smoothability.TangentSpinLift
