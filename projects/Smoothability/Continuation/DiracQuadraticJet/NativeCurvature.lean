import Continuation.DiracQuadraticJet.GradedJet
import Continuation.DiracGaugeTrace.NativeTrace
import Continuation.DiracCurvatureSymbol.NativeTensor

/-! The quadratic radial-gauge jet measured by the actual original curvature. -/
noncomputable section
open Bundle Filter TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology Matrix
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (s : TangentSpinLift I M)

private local instance (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
private local instance : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
private local instance (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance

private local instance (x : M) : ContinuousSMul ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℂ S)
private local instance : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle

private local instance smoothConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ :=
  s.spinConnection_contMDiff

/-- A complex one-form with the actual original half-curvature jet has quadratic
second chirality trace equal to one half of the original curvature-square trace. -/
theorem spinor_quadratic_trace_of_half_curvature_jet :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ p : M, ∀ D : TangentSpace I p → TangentSpace I p →L[ℝ] S →L[ℂ] S,
      ContDiffAt ℝ 2 D 0 → D 0 = 0 →
      (∀ X Y : TangentSpace I p, ∀ u : S,
        fderiv ℝ D 0 X Y u = (1 / 2 : ℝ) •
          (s.spinorConnectionChart p).continuousLinearMapAt ℝ p
            (s.spinConnection.curvatureTensor p X Y
              ((s.spinorConnectionChart p).symmL ℝ p u))) →
      ∀ (Z : TangentSpace I p → TangentSpace I p) (q : TangentSpace I p → ℝ),
        ContDiffAt ℝ 2 Z 0 → ContDiffAt ℝ 2 q 0 →
        let φ := fun v => q v • Matrix.trace (chirality * LinearMap.toMatrix'
          ((D v (Z v)).comp (D v (Z v))).toLinearMap)
        φ 0 = 0 ∧ fderiv ℝ φ 0 = 0 ∧ ∀ X : TangentSpace I p,
          fderiv ℝ (fun v => fderiv ℝ φ v X) 0 X =
            (q 0 / 2 : ℝ) • LinearMap.trace ℂ (s.spinorCore.Fiber p)
              ((Matrix.toLin' chirality).comp
                ((s.complexSpinConnectionCurvature p X (Z 0)).comp
                  (s.complexSpinConnectionCurvature p X (Z 0))).toLinearMap) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro p D hD hzero hjet Z q hZ hq
  obtain ⟨hval, hfirst, hsecond⟩ :=
    chirality_trace_weighted_oneForm_quadratic_jet hD hZ hq hzero
  refine ⟨hval, hfirst, ?_⟩
  intro X
  let e₀ := s.spinorConnectionChart p
  have hp : p ∈ e₀.baseSet := s.smoothFrameLiftCover.mem_cover p
  let e := e₀.continuousLinearEquivAt ℂ p hp
  let C := s.complexSpinConnectionCurvature p X (Z 0)
  let Ω : S →L[ℂ] S := e.toContinuousLinearMap.comp (C.comp e.symm.toContinuousLinearMap)
  have he (u : s.spinorCore.Fiber p) : e u = e₀.continuousLinearMapAt ℝ p u :=
    (e₀.continuousLinearMapAt_apply_of_mem ℝ hp u).symm
  have hei (u : S) : e.symm u = e₀.symmL ℝ p u :=
    (e₀.symmL_apply hp u).symm
  have hΩ (u : S) : Ω u = e₀.continuousLinearMapAt ℝ p
      (s.spinConnection.curvatureTensor p X (Z 0) (e₀.symmL ℝ p u)) := by
    exact (he (C (e.symm u))).trans
      (congrArg (fun w : s.spinorCore.Fiber p => e₀.continuousLinearMapAt ℝ p
        (s.spinConnection.curvatureTensor p X (Z 0) w)) (hei u))
  have hj : fderiv ℝ D 0 X (Z 0) = (1 / 2 : ℝ) • Ω := by
    apply ContinuousLinearMap.ext
    intro u
    exact (hjet X (Z 0) u).trans (congrArg (fun w : S => (1 / 2 : ℝ) • w) (hΩ u).symm)
  have hτ : Matrix.trace (chirality * LinearMap.toMatrix' (Ω.comp Ω).toLinearMap) =
      LinearMap.trace ℂ (s.spinorCore.Fiber p)
        ((Matrix.toLin' chirality).comp (C.comp C).toLinearMap) := by
    have ht := s.spinor_chirality_trace_gauge p p hp (ContinuousLinearEquiv.refl ℂ S)
      (fun _ => rfl) (C.comp C)
    have hc : ((e.trans (ContinuousLinearEquiv.refl ℂ S).symm).toLinearEquiv.conj
        (C.comp C).toLinearMap) = (Ω.comp Ω).toLinearMap := by
      apply LinearMap.ext
      intro u
      change e (C (C (e.symm u))) = e (C (e.symm (e (C (e.symm u)))))
      rw [e.symm_apply_apply]
    have hm : LinearMap.trace ℂ S ((Matrix.toLin' chirality).comp
        (Ω.comp Ω).toLinearMap) =
        Matrix.trace (chirality * LinearMap.toMatrix' (Ω.comp Ω).toLinearMap) := by
      rw [← Matrix.toLin'_toMatrix' (Ω.comp Ω).toLinearMap, ← Matrix.toLin'_mul,
        Matrix.trace_toLin'_eq, LinearMap.toMatrix'_toLin']
    exact hm.symm.trans ((congrArg (fun T : S →ₗ[ℂ] S =>
      LinearMap.trace ℂ S ((Matrix.toLin' chirality).comp T)) hc).symm.trans ht.symm)
  have hmat (r : ℝ) (T : S →ₗ[ℂ] S) :
      LinearMap.toMatrix' (r • T) = r • LinearMap.toMatrix' T := by
    ext i j
    rfl
  have hs := hsecond X X
  rw [hj] at hs
  simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
    ContinuousLinearMap.toLinearMap_smul, hmat,
    Matrix.mul_smul, Matrix.trace_smul] at hs
  rw [hτ] at hs
  convert hs using 1
  module

end Smoothability.TangentSpinLift
