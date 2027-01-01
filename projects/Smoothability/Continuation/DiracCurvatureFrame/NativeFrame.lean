import Continuation.DiracCurvatureFrame.BilinearTrace
import Continuation.DiracCurvatureSquare.NativeTrace
import Continuation.DiracCurvatureContraction.NativeRiemann
import TauCeti.Analysis.Normed.Module.Trace

/-! Frame independence of the original graded spin-curvature-square contraction. -/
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
private local instance spinorComplexSpace (x : M) : NormedSpace ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ S)
private local instance spinorTower (x : M) : IsScalarTower ℝ ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsScalarTower ℝ ℂ S)
private local instance spinorComplexFinite (x : M) : FiniteDimensional ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℂ S)
private local instance spinorComplexBundle : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle

open PositiveCliffordQuaternionic
private def gradedBilinear : (S →L[ℂ] S) →ₗ[ℝ] (S →L[ℂ] S) →ₗ[ℝ] ℂ :=
  let End := S →L[ℂ] S
  let Γ : End := (Matrix.toLin' chirality).toContinuousLinearMap
  let ℓ : End →L[ℂ] ℂ := (TauCeti.traceCLM ℂ S).comp
    (ContinuousLinearMap.compL ℂ S S S Γ)
  let K : End →L[ℂ] End →L[ℂ] ℂ :=
    (ContinuousLinearMap.compL ℂ End End ℂ ℓ).comp (ContinuousLinearMap.compL ℂ S S S)
  let Q : End →L[ℝ] End →L[ℝ] ℂ :=
    ((ContinuousLinearMap.restrictScalarsL ℂ End ℂ ℝ ℂ).comp K).restrictScalars ℝ
  Q.toLinearMap₁₂

private def curvatureBilinear (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      (s.spinorCore.Fiber x →L[ℂ] s.spinorCore.Fiber x) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  refine LinearMap.mk₂ ℝ (s.complexSpinConnectionCurvature x) ?_ ?_ ?_ ?_
  · intro u v w
    apply ContinuousLinearMap.ext
    intro z
    change s.spinConnection.curvatureTensor x (u + v) w z =
      s.spinConnection.curvatureTensor x u w z + s.spinConnection.curvatureTensor x v w z
    simp only [map_add, LinearMap.add_apply]
  · intro a u v
    apply ContinuousLinearMap.ext
    intro z
    change s.spinConnection.curvatureTensor x (a • u) v z =
      a • s.spinConnection.curvatureTensor x u v z
    simp only [map_smul, LinearMap.smul_apply]
  · intro u v w
    apply ContinuousLinearMap.ext
    intro z
    change s.spinConnection.curvatureTensor x u (v + w) z =
      s.spinConnection.curvatureTensor x u v z + s.spinConnection.curvatureTensor x u w z
    simp only [map_add, LinearMap.add_apply]
  · intro a u v
    apply ContinuousLinearMap.ext
    intro z
    change s.spinConnection.curvatureTensor x u (a • v) z =
      a • s.spinConnection.curvatureTensor x u v z
    simp only [map_smul, LinearMap.smul_apply]

/-- The original graded double spin-curvature-square contraction is independent
of the actual quadratic metric frame. No orientation restriction is required on the
outer frame; the original spinor chirality is kept fixed. -/
theorem spin_curvature_square_trace_frame_independent (x : M)
    (e f : (TauCeti.realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap)) :
    (∑ i : Fin 4, ∑ j : Fin 4, LinearMap.trace ℂ (s.spinorCore.Fiber x)
      ((Matrix.toLin' chirality).comp
        ((s.complexSpinConnectionCurvature x (e (Pi.single i 1)) (e (Pi.single j 1))).comp
          (s.complexSpinConnectionCurvature x (e (Pi.single i 1))
            (e (Pi.single j 1)))).toLinearMap)) =
    ∑ i : Fin 4, ∑ j : Fin 4, LinearMap.trace ℂ (s.spinorCore.Fiber x)
      ((Matrix.toLin' chirality).comp
        ((s.complexSpinConnectionCurvature x (f (Pi.single i 1)) (f (Pi.single j 1))).comp
          (s.complexSpinConnectionCurvature x (f (Pi.single i 1))
            (f (Pi.single j 1)))).toLinearMap) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let b := fun q : (TauCeti.realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap) =>
    (Pi.basisFun ℝ (Fin 4)).map q.toLinearEquiv
  have hb (q : (TauCeti.realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap)) (i : Fin 4) :
      b q i = q (Pi.single i 1) := by simp [b, Pi.basisFun_apply]
  have ho (q : (TauCeti.realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap)) : Orthonormal ℝ (b q) := by
    rw [orthonormal_iff_ite]
    intro i j
    change s.metric.inner x (b q i) (b q j) = _
    rw [hb, hb]
    change (s.metric.inner x).toBilinForm (q (Pi.single i 1)) (q (Pi.single j 1)) = _
    rw [bilin_positiveCliffordFrame_coordinate (s.metric.inner x).toBilinForm
      (s.metric.symm x) q]
    simp [Pi.single_apply]
  let End := s.spinorCore.Fiber x →L[ℂ] s.spinorCore.Fiber x
  let Q : End →ₗ[ℝ] End →ₗ[ℝ] ℂ := gradedBilinear
  have hA (u v : TangentSpace I x) :
      curvatureBilinear s x u v = s.complexSpinConnectionCurvature x u v := rfl
  have hQ (T N : End) : Q T N = LinearMap.trace ℂ (s.spinorCore.Fiber x)
      ((Matrix.toLin' chirality).comp (T.comp N).toLinearMap) := rfl
  have h := ((b e).toOrthonormalBasis (ho e)).sum_bilinear_quadratic_eq
    ((b f).toOrthonormalBasis (ho f)) (curvatureBilinear s x) Q
  simpa only [Module.Basis.coe_toOrthonormalBasis, hb, hA, hQ] using h

/-- The original smooth spin-frame columns give the same graded curvature-square
contraction as any actual quadratic metric frame at the same point. -/
theorem spin_curvature_square_trace_fixed_frame
    (c : s.SmoothFrameLiftCover) (a x : M) (hx : x ∈ c.cover a)
    (e : (TauCeti.realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap)) :
    (∑ i : Fin 4, ∑ j : Fin 4, LinearMap.trace ℂ (s.spinorCore.Fiber x)
      ((Matrix.toLin' chirality).comp
        ((s.complexSpinConnectionCurvature x (c.frameColumn a i x) (c.frameColumn a j x)).comp
          (s.complexSpinConnectionCurvature x (c.frameColumn a i x)
            (c.frameColumn a j x))).toLinearMap)) =
    ∑ i : Fin 4, ∑ j : Fin 4, LinearMap.trace ℂ (s.spinorCore.Fiber x)
      ((Matrix.toLin' chirality).comp
        ((s.complexSpinConnectionCurvature x (e (Pi.single i 1)) (e (Pi.single j 1))).comp
          (s.complexSpinConnectionCurvature x (e (Pi.single i 1))
            (e (Pi.single j 1)))).toLinearMap) := by
  let f := s.projectedFrameAt (c.localSection a ⟨x, hx⟩) x (c.localSection_proj a ⟨x, hx⟩)
  have hf (i : Fin 4) : c.frameColumn a i x = f (Pi.single i 1) := c.frameColumn_on a i x hx
  refine Eq.trans ?_ (s.spin_curvature_square_trace_frame_independent x f e)
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hf, hf]

end Smoothability.TangentSpinLift
