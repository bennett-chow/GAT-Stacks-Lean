import Continuation.DiracCurvatureContraction.All
import Continuation.DiracLocalOperator.NativeSource
import Continuation.DiracCurvatureContraction.CliffordContraction
import Continuation.DiracCurvatureContraction.NativeRiemann
import Continuation.DiracCurvatureContraction.NativeMatrix
import Continuation.DiracCurvatureContraction.NativeFrame
import Continuation.DiracCurvatureSymbol.NativeBivector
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

/-! Consumers retain original Dirac operators and the same genuine local heat source. -/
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

example (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y))) (x : M) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    s.spinCurvatureEndomorphism x =
      (s.metric.scalarCurvature x / 4 : ℝ) • ContinuousLinearMap.id ℝ (s.spinorCore.Fiber x) ∧
    s.spinorDirac (s.spinorDirac ψ) x = s.spinorRoughLaplacian ψ hψ x +
      (s.metric.scalarCurvature x / 4 : ℝ) • ψ x := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  exact ⟨s.spinCurvatureEndomorphism_eq_scalarCurvature x,
    s.spinorDirac_sq_eq_roughLaplacian_add_scalarCurvature ψ hψ x⟩

end Smoothability.TangentSpinLift

noncomputable section

open Bundle Set
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)

private local instance sourceSpinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance sourceSpinorSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance sourceSpinorComplexSMul (x : M) :
    ContinuousSMul ℂ (s.spinorCore.Fiber x) := inferInstanceAs (ContinuousSMul ℂ S)
private local instance sourceSpinorT2 (x : M) : T2Space (s.spinorCore.Fiber x) :=
  inferInstanceAs (T2Space S)
private local instance sourceSpinorFinite (x : M) : FiniteDimensional ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℂ S)
private local instance sourceSpinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance sourceSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance sourceSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

example
    {W : Set (M × M)} (hW : IsOpen W)
    (A : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2)
    (hA : ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z : TotalSpace S s.spinorCore.Fiber × M =>
        (⟨z.2, A (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
          {z | (z.1.proj, z.2) ∈ W}) :
    ∃ F : ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
      (∀ q ∈ W, ∀ v : s.spinorCore.Fiber q.1,
        F q v = rawBundleConnLap s.metric s.spinConnection (fun y => A (q.1, y) v) q.2 -
          (s.metric.scalarCurvature q.2 / 4 : ℝ) • A q v) ∧
      (∀ q ∉ W, F q = 0) ∧
      ContMDiffOn ((I.prod 𝓘(ℝ, S)).prod I) (I.prod 𝓘(ℝ, S)) ∞
        (fun z : TotalSpace S s.spinorCore.Fiber × M =>
          (⟨z.2, F (z.1.proj, z.2) z.1.2⟩ : TotalSpace S s.spinorCore.Fiber))
            {z | (z.1.proj, z.2) ∈ W} := by
  obtain ⟨F, hF, hzero, hsm⟩ := exists_originalLocalHeatSource s hW A hA
  refine ⟨F, ?_, hzero, hsm⟩
  intro q hq v
  rw [hF q hq v, s.spinCurvatureEndomorphism_eq_scalarCurvature q.2]
  rfl

end Smoothability.SpinSpinCCompatibility

namespace Smoothability.PositiveCliffordQuaternionic
open scoped Matrix

example : (∑ i : Fin 4, ∑ j : Fin 4, ((1 : Matrix (Fin 4) (Fin 4) ℝ) i j : ℂ) •
    (symbol (Pi.single i 1) * symbol (Pi.single j 1))) =
      (4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  simpa using symbol_pair_contraction (1 : Matrix (Fin 4) (Fin 4) ℝ) (by simp)

end Smoothability.PositiveCliffordQuaternionic
