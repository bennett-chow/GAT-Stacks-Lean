import Continuation.DiracComplexGauge.ChartChirality
import Continuation.DiracGaugeTrace.TraceConjugacy

/-! Graded trace in the original chart and actual complex gauge. -/
noncomputable section
open Bundle Filter TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology Matrix
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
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

/-- The original full-fiber graded trace is unchanged by the original complex chart and
a complex frame preserving the original chirality. The conjugation uses the actual inverse. -/
theorem spinor_chirality_trace_gauge (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (Q : S ≃L[ℂ] S)
    (hQ : ∀ u : S, Q (chirality *ᵥ u) = chirality *ᵥ Q u)
    (T : s.spinorCore.Fiber x →L[ℂ] s.spinorCore.Fiber x) :
    let e := (s.spinorConnectionChart a).continuousLinearEquivAt ℂ x hx
    LinearMap.trace ℂ (s.spinorCore.Fiber x) ((Matrix.toLin' chirality).comp T.toLinearMap) =
      LinearMap.trace ℂ S ((Matrix.toLin' chirality).comp
        ((e.trans Q.symm).toLinearEquiv.conj T.toLinearMap)) := by
  dsimp only
  let e := (s.spinorConnectionChart a).continuousLinearEquivAt ℂ x hx
  have he (u : s.spinorCore.Fiber x) : e u =
      (s.spinorConnectionChart a).continuousLinearMapAt ℝ x u := by
    exact ((s.spinorConnectionChart a).continuousLinearMapAt_apply_of_mem ℝ hx u).symm
  have heΓ (u : s.spinorCore.Fiber x) : e (chirality *ᵥ u) = chirality *ᵥ e u :=
    (he (chirality *ᵥ u)).trans ((s.spinorConnectionChart_chirality a x hx u).trans
      (congrArg (fun w : S => chirality *ᵥ w) (he u).symm))
  have hQΓ (u : S) : Q.symm (chirality *ᵥ u) = chirality *ᵥ Q.symm u := by
    apply Q.injective
    rw [Q.apply_symm_apply, hQ, Q.apply_symm_apply]
  apply (LinearMap.trace_comp_conj_of_intertwining (e.trans Q.symm).toLinearEquiv
    (Matrix.toLin' chirality) (Matrix.toLin' chirality) ?_ T.toLinearMap).symm
  intro u
  exact (congrArg Q.symm (heΓ u)).trans (hQΓ (e u))

end Smoothability.TangentSpinLift
