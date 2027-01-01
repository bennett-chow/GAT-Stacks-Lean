import Continuation.DiracComplexCurvature.OriginalComplex
import Continuation.DiracNativeCurvature.ParallelCurvature
import Smoothability.Topology.TangentSpinorCurvatureEndomorphism
import Smoothability.Topology.TangentSpinConnectionComplex
import Continuation.SpinCCompatibility.Donor.ComplexSmoothSections

/-! Complex bundling of the actual original pointwise spin connection curvature. -/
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

/-- The original spin connection curvature, bundled complex-linearly without changing its value. -/
def complexSpinConnectionCurvature (x : M) (u v : TangentSpace I x) :
    s.spinorCore.Fiber x →L[ℂ] s.spinorCore.Fiber x := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  exact
    { toFun := s.spinConnection.curvatureTensor x u v
      map_add' := (s.spinConnection.curvatureTensor x u v).map_add
      map_smul' := fun a z => s.spinConnection_curvatureTensor_complex_smul x u v a z
      cont := (s.spinConnection.curvatureTensorCLM x u v).continuous }

/-- Forgetting complex scalars recovers the exact original real curvature operator. -/
theorem complexSpinConnectionCurvature_restrictScalars (x : M)
    (u v : TangentSpace I x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    (s.complexSpinConnectionCurvature x u v).restrictScalars ℝ =
      s.spinConnection.curvatureTensorCLM x u v := rfl

/-- The complex bundle retains each literal original pointwise curvature value. -/
theorem complexSpinConnectionCurvature_apply (x : M)
    (u v : TangentSpace I x) (z : s.spinorCore.Fiber x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    s.complexSpinConnectionCurvature x u v z = s.spinConnection.curvatureTensor x u v z := rfl

end Smoothability.TangentSpinLift
