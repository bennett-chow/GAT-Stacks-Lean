import Continuation.DiracGaugeTransform.GaugeTransform

/-! Constant symmetries and bilinear forms under actual differentiable frame changes. -/
noncomputable section
open Filter
open scoped Topology
namespace DifferentialGeometry.Geometry.Connection
variable {V E F G : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem frame_eval_hasFDerivAt {P : V → E ≃L[ℝ] F} {x : V}
    (hP : DifferentiableAt ℝ (fun y => (P y).toContinuousLinearMap) x) (u : E) :
    HasFDerivAt (fun y => P y u)
      ((fderiv ℝ (fun y => (P y).toContinuousLinearMap) x).flip u) x := by
  simpa only [ContinuousLinearMap.comp_zero, zero_add] using!
    hP.hasFDerivAt.clm_apply (hasFDerivAt_const u x)

/-- A differentiable change of frame that intertwines two constant endomorphisms
transports connection compatibility with one to compatibility with the other. -/
theorem gaugeTransformConnectionForm_commutes
    {A : V → V →L[ℝ] F →L[ℝ] F} {P : V → E ≃L[ℝ] F} {x : V}
    (hP : DifferentiableAt ℝ (fun y => (P y).toContinuousLinearMap) x)
    (L : E →L[ℝ] E) (N : F →L[ℝ] F)
    (hPN : ∀ᶠ y in 𝓝 x, ∀ u, P y (L u) = N (P y u))
    (hAN : ∀ X u, A x X (N u) = N (A x X u)) (X : V) (u : E) :
    gaugeTransformConnectionForm A P x X (L u) =
      L (gaugeTransformConnectionForm A P x X u) := by
  have heq : (fun y => P y (L u)) =ᶠ[𝓝 x] fun y => N (P y u) :=
    hPN.mono (fun y hy => hy u)
  have hd := (frame_eval_hasFDerivAt hP (L u)).unique
    ((N.hasFDerivAt.comp x (frame_eval_hasFDerivAt hP u)).congr_of_eventuallyEq heq)
  have hdX : fderiv ℝ (fun y => (P y).toContinuousLinearMap) x X (L u) =
      N (fderiv ℝ (fun y => (P y).toContinuousLinearMap) x X u) :=
    congrArg (fun T : V →L[ℝ] F => T X) hd
  have hinv (v : F) : (P x).symm (N v) = L ((P x).symm v) := by
    apply (P x).injective
    rw [(P x).apply_symm_apply, hPN.self_of_nhds, (P x).apply_symm_apply]
  rw [gaugeTransformConnectionForm_apply, gaugeTransformConnectionForm_apply, hdX,
    hPN.self_of_nhds, hAN, ← map_add N, hinv]

/-- Changes of frame preserving a fixed bilinear pairing transport infinitesimal
pairing compatibility of the actual connection form. -/
theorem gaugeTransformConnectionForm_bilinear
    {A : V → V →L[ℝ] F →L[ℝ] F} {P : V → E ≃L[ℝ] F} {x : V}
    (hP : DifferentiableAt ℝ (fun y => (P y).toContinuousLinearMap) x)
    (B : E →L[ℝ] E →L[ℝ] G) (C : F →L[ℝ] F →L[ℝ] G)
    (hPC : ∀ᶠ y in 𝓝 x, ∀ u v, C (P y u) (P y v) = B u v)
    (hAC : ∀ X u v, C (A x X u) v + C u (A x X v) = 0)
    (X : V) (u v : E) :
    B (gaugeTransformConnectionForm A P x X u) v +
      B u (gaugeTransformConnectionForm A P x X v) = 0 := by
  have heq : (fun y => C (P y u) (P y v)) =ᶠ[𝓝 x] fun _ => B u v :=
    hPC.mono (fun y hy => hy u v)
  have hd := (C.hasFDerivAt_of_bilinear
    (frame_eval_hasFDerivAt hP u) (frame_eval_hasFDerivAt hP v)).unique
      ((hasFDerivAt_const (B u v) x).congr_of_eventuallyEq heq)
  have hdX :
      C (P x u) (fderiv ℝ (fun y => (P y).toContinuousLinearMap) x X v) +
      C (fderiv ℝ (fun y => (P y).toContinuousLinearMap) x X u) (P x v) = 0 :=
    congrArg (fun T : V →L[ℝ] G => T X) hd
  rw [← hPC.self_of_nhds (gaugeTransformConnectionForm A P x X u) v,
    ← hPC.self_of_nhds u (gaugeTransformConnectionForm A P x X v),
    gaugeTransformConnectionForm_apply, gaugeTransformConnectionForm_apply,
    (P x).apply_symm_apply, (P x).apply_symm_apply]
  simp only [map_add, add_apply]
  have hA := hAC X (P x u) (P x v)
  calc
    _ = (C (P x u) (fderiv ℝ (fun y => (P y).toContinuousLinearMap) x X v) +
          C (fderiv ℝ (fun y => (P y).toContinuousLinearMap) x X u) (P x v)) +
        (C (A x X (P x u)) (P x v) + C (P x u) (A x X (P x v))) := by abel
    _ = 0 := by rw [hdX, hA, add_zero]

end DifferentialGeometry.Geometry.Connection
