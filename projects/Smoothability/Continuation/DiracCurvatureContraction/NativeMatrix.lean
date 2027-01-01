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

/-! The original Dirac curvature endomorphism as a contraction of original tangent curvature. -/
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

private theorem spin_curvature_matrix (x : M) (u v : TangentSpace I x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let e : (TauCeti.realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap) :=
    (s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame
    LinearMap.toMatrix' (s.complexSpinConnectionCurvature x u v).toLinearMap =
      -((1 / 4 : ℂ) • ∑ k : Fin 4, ∑ l : Fin 4,
        (s.metric.inner x (s.tangentMetricConnection.curvatureTensor x u v
          (e (Pi.single k 1))) (e (Pi.single l 1)) : ℂ) •
            (symbol (Pi.single k 1) * symbol (Pi.single l 1))) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let e : (TauCeti.realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap) :=
    (s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame
  let A := LinearMap.toMatrix' (e.symm.toLinearMap.comp
    ((s.tangentMetricConnection.curvatureTensor x u v).comp e.toLinearMap))
  have hA (k l : Fin 4) : A k l =
      -s.metric.inner x (s.tangentMetricConnection.curvatureTensor x u v
        (e (Pi.single k 1))) (e (Pi.single l 1)) := by
    change e.symm (s.tangentMetricConnection.curvatureTensor x u v (e (Pi.single l 1))) k = _
    rw [bilin_positiveCliffordFrame_inverse_coordinate (s.metric.inner x).toBilinForm
      (s.metric.symm x) e]
    have h := s.tangentMetricConnection_curvatureTensor_metric x u v
      (e (Pi.single k 1)) (e (Pi.single l 1))
    dsimp only at h
    change s.metric.inner x (e (Pi.single k 1))
      (s.tangentMetricConnection.curvatureTensor x u v (e (Pi.single l 1))) = _
    linarith
  dsimp only
  rw [s.toMatrix_complexSpinConnectionCurvature x u v]
  change (1 / 4 : ℂ) • (∑ k, ∑ l, (A k l : ℂ) • _) = _
  simp only [hA, Complex.ofReal_neg, neg_smul, Finset.sum_neg_distrib, smul_neg]
  rfl

omit [T2Space M] in
private theorem negative_symbol_pair (x : M) (i j : Fin 4) (z : S) :
    let e : (TauCeti.realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap) :=
    (s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame
    s.tangentCliffordFiber x (e (Pi.single i 1))
      (s.tangentCliffordFiber x (e (Pi.single j 1)) z) =
        -((symbol (Pi.single i 1) * symbol (Pi.single j 1)) *ᵥ z) := by
  let e : (TauCeti.realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap) :=
    (s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame
  change (-Complex.I) • (symbol (e.symm (e (Pi.single i 1))) *ᵥ
    ((-Complex.I) • (symbol (e.symm (e (Pi.single j 1))) *ᵥ z))) = _
  rw [e.symm_apply_apply, e.symm_apply_apply, Matrix.mulVec_smul, smul_smul,
    neg_mul_neg, Complex.I_mul_I, neg_one_smul, Matrix.mulVec_mulVec]

/-- The matrix of the original Dirac curvature endomorphism is one eighth of the
four-Clifford contraction of the original metric-lowered tangent curvature. -/
theorem toMatrix_complexSpinCurvatureEndomorphism (x : M) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let e : (TauCeti.realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap) :=
    (s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame
    let R := fun i j k l : Fin 4 => s.metric.inner x
      (s.tangentMetricConnection.curvatureTensor x (e (Pi.single i 1))
        (e (Pi.single j 1)) (e (Pi.single k 1))) (e (Pi.single l 1))
    LinearMap.toMatrix' (s.complexSpinCurvatureEndomorphism x).toLinearMap =
      (1 / 8 : ℂ) • ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        (R i j k l : ℂ) • (symbol (Pi.single i 1) * symbol (Pi.single j 1) *
          symbol (Pi.single k 1) * symbol (Pi.single l 1)) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let e : (TauCeti.realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap) :=
    (s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame
  let γ := fun i : Fin 4 => symbol (Pi.single i 1)
  let R := fun i j k l : Fin 4 => s.metric.inner x
    (s.tangentMetricConnection.curvatureTensor x (e (Pi.single i 1))
      (e (Pi.single j 1)) (e (Pi.single k 1))) (e (Pi.single l 1))
  let B := fun i j : Fin 4 => LinearMap.toMatrix'
    (s.complexSpinConnectionCurvature x (e (Pi.single i 1)) (e (Pi.single j 1))).toLinearMap
  have hB (i j : Fin 4) (z : S) : B i j *ᵥ z =
      s.spinConnection.curvatureTensor x (e (Pi.single i 1)) (e (Pi.single j 1)) z := by
    change LinearMap.toMatrix' (show S →ₗ[ℂ] S from
      (s.complexSpinConnectionCurvature x (e (Pi.single i 1))
        (e (Pi.single j 1))).toLinearMap) *ᵥ z = _
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hBR (i j : Fin 4) : B i j =
      -((1 / 4 : ℂ) • ∑ k, ∑ l, (R i j k l : ℂ) • (γ k * γ l)) :=
    spin_curvature_matrix s x (e (Pi.single i 1)) (e (Pi.single j 1))
  have hmatrix : -(∑ i, ∑ j, γ i * γ j * B i j) =
      (1 / 4 : ℂ) • ∑ i, ∑ j, ∑ k, ∑ l,
        (R i j k l : ℂ) • (γ i * γ j * γ k * γ l) := by
    simp only [hBR, mul_neg, mul_smul_comm, Finset.mul_sum,
      Finset.sum_neg_distrib, neg_neg, ← Finset.smul_sum, ← mul_assoc]
  dsimp only
  apply Matrix.ext_iff_mulVec.mpr
  intro z
  change LinearMap.toMatrix' (show S →ₗ[ℂ] S from
      (s.complexSpinCurvatureEndomorphism x).toLinearMap) *ᵥ z = _
  rw [LinearMap.toMatrix'_mulVec]
  change s.spinCurvatureEndomorphism x z = _
  rw [s.spinCurvatureEndomorphism_in_frame x e z]
  have hsum : (∑ i, ∑ j,
      s.tangentCliffordFiber x (e (Pi.single i 1))
        (s.tangentCliffordFiber x (e (Pi.single j 1))
          (s.spinConnection.curvatureTensor x (e (Pi.single i 1))
            (e (Pi.single j 1)) z))) =
        (-(∑ i, ∑ j, γ i * γ j * B i j)) *ᵥ z := by
    rw [Matrix.neg_mulVec]
    simp only [Matrix.sum_mulVec, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have h := negative_symbol_pair s x i j
      (s.spinConnection.curvatureTensor x (e (Pi.single i 1)) (e (Pi.single j 1)) z)
    change _ = -((γ i * γ j * B i j) *ᵥ z)
    rw [← Matrix.mulVec_mulVec, hB]
    exact h
  rw [hsum, hmatrix, Matrix.smul_mulVec]
  let Q : Mat := ∑ i, ∑ j, ∑ k, ∑ l,
    (R i j k l : ℂ) • (γ i * γ j * γ k * γ l)
  change (1 / 2 : ℝ) • ((1 / 4 : ℂ) • (Q *ᵥ z)) = ((1 / 8 : ℂ) • Q) *ᵥ z
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.smul_mulVec, smul_smul]
  change (((1 / 2 : ℝ) : ℂ) * (1 / 4 : ℂ)) • (Q *ᵥ z) = (1 / 8 : ℂ) • (Q *ᵥ z)
  norm_num


end Smoothability.TangentSpinLift
