import Continuation.DiracCurvatureSymbol.All
import Continuation.DiracCurvatureSymbol.NativeSymbol
import Continuation.DiracCurvatureSymbol.NativeQuaternionic
import Continuation.DiracCurvatureSymbol.NativeHermitian
import Continuation.DiracCurvatureSymbol.NativeTangent
import Continuation.DiracCurvatureSymbol.NativeTensor
import Continuation.DiracSpinBivector.All
import Continuation.DiracComplexCurvature.OriginalComplex
import Continuation.DiracNativeCurvature.ParallelCurvature
import Smoothability.Topology.TangentSpinorCurvatureEndomorphism
import Smoothability.Topology.TangentSpinConnectionComplex
import Continuation.SpinCCompatibility.Donor.ComplexSmoothSections

/-! Consumers keep the actual curvature, original symbol, original symmetries and metric. -/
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
private local instance smoothTangentConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.tangentMetricConnection ∞ :=
  s.tangentMetricConnection_contMDiff

private local instance spinorComplexSMul (x : M) : ContinuousSMul ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℂ S)
private local instance spinorComplexBundle : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle

open PositiveCliffordQuaternionic
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothnessThree
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "SpinFour" => spinGroup (TauCeti.realCliffordForm 4 0)
local notation "Mat" => Matrix (Fin 4) (Fin 4) ℂ

example (x : M) (u v : TangentSpace I x) :
    LinearMap.trace ℂ (s.spinorCore.Fiber x) ((Matrix.toLin' chirality).comp
      (s.complexSpinConnectionCurvature x u v).toLinearMap) = 0 := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  have htrace : LinearMap.trace ℂ (s.spinorCore.Fiber x) ((Matrix.toLin' chirality).comp
      (s.complexSpinConnectionCurvature x u v).toLinearMap) =
      Matrix.trace (chirality * LinearMap.toMatrix'
        (s.complexSpinConnectionCurvature x u v).toLinearMap) := by
    let B : S →ₗ[ℂ] S := (s.complexSpinConnectionCurvature x u v).toLinearMap
    change LinearMap.trace ℂ S ((Matrix.toLin' chirality).comp B) =
      Matrix.trace (chirality * LinearMap.toMatrix' B)
    rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  rw [htrace, s.toMatrix_complexSpinConnectionCurvature x u v]
  simp only [mul_smul_comm, Finset.mul_sum, Matrix.trace_smul, Matrix.trace_sum,
    ← mul_assoc, trace_chirality_symbol_mul, smul_zero, Finset.sum_const_zero]

example (x : M) (u v w : TangentSpace I x) (z q : s.spinorCore.Fiber x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    (s.complexSpinConnectionCurvature x u v).restrictScalars ℝ =
        s.spinConnection.curvatureTensorCLM x u v ∧
    s.spinConnection.curvatureTensor x u v (s.tangentSymbolFiber x w z) =
      s.tangentSymbolFiber x (s.tangentMetricConnection.curvatureTensor x u v w) z +
        s.tangentSymbolFiber x w (s.spinConnection.curvatureTensor x u v z) ∧
    s.spinConnection.curvatureTensor x u v (s.spinorQuaternionicFiber x z) =
      s.spinorQuaternionicFiber x (s.spinConnection.curvatureTensor x u v z) ∧
    s.spinorHermitianFiber x (s.spinConnection.curvatureTensor x u v z) q +
      s.spinorHermitianFiber x z (s.spinConnection.curvatureTensor x u v q) = 0 := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  exact ⟨s.complexSpinConnectionCurvature_restrictScalars x u v,
    s.spinConnection_curvatureTensor_tangentSymbol x u v w z,
    s.spinConnection_curvatureTensor_quaternionic x u v z,
    s.spinConnection_curvatureTensor_hermitian x u v z q⟩

end Smoothability.TangentSpinLift
