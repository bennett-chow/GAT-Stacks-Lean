import Continuation.DiracCurvatureSquare.BivectorTrace
import Continuation.DiracCurvatureSymbol.NativeBivector

/-! Original spin-curvature products as oriented original tangent-curvature contractions. -/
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

private theorem trace_product (T N : S →L[ℂ] S) :
    LinearMap.trace ℂ S ((Matrix.toLin' chirality).comp (T.comp N).toLinearMap) =
      Matrix.trace (chirality * LinearMap.toMatrix' T.toLinearMap *
        LinearMap.toMatrix' N.toLinearMap) := by
  have h (L : S →ₗ[ℂ] S) : LinearMap.trace ℂ S L = Matrix.trace (LinearMap.toMatrix' L) := by
    rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_toMatrix']
  rw [h]
  change Matrix.trace (LinearMap.toMatrix' ((Matrix.toLin' chirality).comp
    (T.toLinearMap.comp N.toLinearMap))) = _
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
    ← mul_assoc]

/-- The original graded trace of two actual spin-curvature operators is the
oriented determinant contraction of the original tangent curvature matrices.
All four tangent arguments and the original principal identity frame are retained. -/
theorem chirality_trace_complexSpinConnectionCurvature_mul
    (x : M) (u v w z : TangentSpace I x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let e := (s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame
    let A := LinearMap.toMatrix' (e.symm.toLinearMap.comp
      ((s.tangentMetricConnection.curvatureTensor x u v).comp e.toLinearMap))
    let B := LinearMap.toMatrix' (e.symm.toLinearMap.comp
      ((s.tangentMetricConnection.curvatureTensor x w z).comp e.toLinearMap))
    LinearMap.trace ℂ (s.spinorCore.Fiber x) ((Matrix.toLin' chirality).comp
      ((s.complexSpinConnectionCurvature x u v).comp
        (s.complexSpinConnectionCurvature x w z)).toLinearMap) =
      (((-1 / 4 : ℝ) * ∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
        A i j * B k l *
          Matrix.det ![Pi.single i 1, Pi.single j 1, Pi.single k 1, Pi.single l 1] : ℝ) : ℂ) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  dsimp only
  let e := (s.frameProjection (⟨x, (1 : SpinFour)⟩ : s.TotalSpace)).frame
  let A := LinearMap.toMatrix' (e.symm.toLinearMap.comp
    ((s.tangentMetricConnection.curvatureTensor x u v).comp e.toLinearMap))
  let B := LinearMap.toMatrix' (e.symm.toLinearMap.comp
    ((s.tangentMetricConnection.curvatureTensor x w z).comp e.toLinearMap))
  let T := s.complexSpinConnectionCurvature x u v
  let N := s.complexSpinConnectionCurvature x w z
  have ht : LinearMap.trace ℂ (s.spinorCore.Fiber x) ((Matrix.toLin' chirality).comp
      (T.comp N).toLinearMap) =
        Matrix.trace (chirality * LinearMap.toMatrix' T.toLinearMap *
          LinearMap.toMatrix' N.toLinearMap) := trace_product T N
  refine ht.trans ?_
  have hT := s.toMatrix_complexSpinConnectionCurvature x u v
  have hN := s.toMatrix_complexSpinConnectionCurvature x w z
  change LinearMap.toMatrix' T.toLinearMap = (1 / 4 : ℂ) •
    (∑ i : Fin 4, ∑ j : Fin 4, (A i j : ℂ) •
      (symbol (Pi.single i 1) * symbol (Pi.single j 1))) at hT
  change LinearMap.toMatrix' N.toLinearMap = (1 / 4 : ℂ) •
    (∑ i : Fin 4, ∑ j : Fin 4, (B i j : ℂ) •
      (symbol (Pi.single i 1) * symbol (Pi.single j 1))) at hN
  rw [hT, hN]
  simpa only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat] using
    trace_chirality_bivector_mul (fun i j => (A i j : ℂ)) (fun i j => (B i j : ℂ))

end Smoothability.TangentSpinLift
