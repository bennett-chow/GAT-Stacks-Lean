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

/-! The original Dirac curvature endomorphism equals one quarter of original scalar curvature. -/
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

/-- The actual curvature remainder in the original Dirac square is the original scalar
curvature divided by four, acting on the original real spinor bundle. -/
theorem spinCurvatureEndomorphism_eq_scalarCurvature (x : M) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    s.spinCurvatureEndomorphism x =
      (s.metric.scalarCurvature x / 4 : ℝ) • ContinuousLinearMap.id ℝ (s.spinorCore.Fiber x) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  dsimp only
  let e : (TauCeti.realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap) :=
    (s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame
  let R := fun i j k l : Fin 4 => s.metric.inner x
    (s.tangentMetricConnection.curvatureTensor x (e (Pi.single i 1))
      (e (Pi.single j 1)) (e (Pi.single k 1))) (e (Pi.single l 1))
  have hfirst (i j k l : Fin 4) : R i j k l = -R j i k l := by
    simp only [R, s.tangentMetricConnection.curvatureTensor_antisymm x
      (e (Pi.single i 1)) (e (Pi.single j 1)), LinearMap.neg_apply, map_neg, neg_apply]
  have hlast (i j k l : Fin 4) : R i j k l = -R i j l k := by
    have h := s.tangentMetricConnection_curvatureTensor_metric x
      (e (Pi.single i 1)) (e (Pi.single j 1)) (e (Pi.single k 1)) (e (Pi.single l 1))
    dsimp only at h
    rw [s.metric.symm x (e (Pi.single k 1))] at h
    exact h
  have hpair (i j k l : Fin 4) : R i j k l = R k l i j :=
    s.tangentMetricConnection_curvatureTensor_swap_pairs x
      (e (Pi.single i 1)) (e (Pi.single j 1)) (e (Pi.single k 1)) (e (Pi.single l 1))
  have hcyc (i j k l : Fin 4) : R i j k l + R j k i l + R k i j l = 0 := by
    have h := congrArg (fun v : TangentSpace I x => s.metric.inner x v (e (Pi.single l 1)))
      (s.tangentMetricConnection_curvatureTensor_cyclic x
        (e (Pi.single i 1)) (e (Pi.single j 1)) (e (Pi.single k 1)))
    simpa only [map_add, add_apply, map_zero, zero_apply] using h
  have hscalar : s.metric.scalarCurvature x = ∑ i, ∑ j, R i j j i :=
    s.metric_scalarCurvature_eq_frame_sum x e
  have hmatrix : LinearMap.toMatrix' (s.complexSpinCurvatureEndomorphism x).toLinearMap =
      ((s.metric.scalarCurvature x / 4 : ℝ) : ℂ) • (1 : Mat) := by
    rw [s.toMatrix_complexSpinCurvatureEndomorphism x]
    change (1 / 8 : ℂ) • (∑ i, ∑ j, ∑ k, ∑ l,
      (R i j k l : ℂ) • (symbol (Pi.single i 1) * symbol (Pi.single j 1) *
        symbol (Pi.single k 1) * symbol (Pi.single l 1))) = _
    rw [symbol_riemann_contraction R hfirst hlast hpair hcyc, smul_smul, ← hscalar]
    congr 1
    push_cast
    ring
  ext z
  let K : S →ₗ[ℂ] S := (s.complexSpinCurvatureEndomorphism x).toLinearMap
  let v : S := z
  have h : LinearMap.toMatrix' K *ᵥ v =
      (((s.metric.scalarCurvature x / 4 : ℝ) : ℂ) • (1 : Mat)) *ᵥ v :=
    congrArg (fun A : Mat => A *ᵥ v) hmatrix
  rw [LinearMap.toMatrix'_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  change K v = (s.metric.scalarCurvature x / 4 : ℝ) • v
  exact h.trans (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm

/-- Lichnerowicz's formula for the original Dirac operator, original rough Laplacian,
and the scalar curvature of the original tangent metric. -/
theorem spinorDirac_sq_eq_roughLaplacian_add_scalarCurvature
    (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun y => TotalSpace.mk' S y (ψ y))) (x : M) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    s.spinorDirac (s.spinorDirac ψ) x = s.spinorRoughLaplacian ψ hψ x +
      (s.metric.scalarCurvature x / 4 : ℝ) • ψ x := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  dsimp only
  rw [s.spinorDirac_sq ψ hψ x, s.spinCurvatureEndomorphism_eq_scalarCurvature x]
  rfl

end Smoothability.TangentSpinLift
