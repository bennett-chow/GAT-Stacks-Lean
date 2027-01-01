import Continuation.DiracRadialGaugeSymmetry.GaugeCompatibility
import Continuation.DiracRadialGaugeSymmetry.FrameSymmetry
import Continuation.DiracRadialGaugeSymmetry.HermitianComplex
import Continuation.DeterminantCurvature.Chart.ConnectionForm
import Smoothability.LinearAlgebra.SpinorHermitianPairing

/-! Trace cancellation for the actual connection in original transport frames. -/

noncomputable section
open Bundle Filter Set TauCeti TauCeti.Manifold
open DifferentialGeometry.Geometry.Connection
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

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The actual gauge connection of an original Hermitian quaternionic transport frame
is complex linear, quaternionic and skew-Hermitian near the center, and both its
ordinary and original chirality-weighted traces vanish. -/
theorem spinor_transport_gauge_trace (a : M) {f : V → M} {x : V}
    (hf : ContinuousAt f x) (he : f x ∈ s.smoothFrameLiftCover.cover a)
    {W : Set M} (hW : W ∈ 𝓝 (f x))
    (R : ∀ y, s.spinorCore.Fiber a →L[ℂ] s.spinorCore.Fiber y)
    (hH : ∀ y ∈ W, ∀ u v, s.spinorHermitianFiber y (R y u) (R y v) =
      s.spinorHermitianFiber a u v)
    (hQ : ∀ y ∈ W, ∀ u, R y (s.spinorQuaternionicFiber a u) =
      s.spinorQuaternionicFiber y (R y u))
    (P : V → S ≃L[ℝ] S)
    (hP : ContDiffAt ℝ 1 (fun v => (P v).toContinuousLinearMap) x)
    (hcoord : (fun v => (P v).toContinuousLinearMap) =ᶠ[𝓝 x]
      fun v => ((s.spinorConnectionChart a).continuousLinearMapAt ℝ (f v)).comp
        (((R (f v)).restrictScalars ℝ).comp ((s.spinorConnectionChart a).symmL ℝ a))) :
    let A := IndexTheory.Index.chartConnectionForm s.spinConnection (s.spinorConnectionChart a) f
    ∀ᶠ v in 𝓝 x, ∀ X : V, ∃ D : S →L[ℂ] S,
      D.restrictScalars ℝ = gaugeTransformConnectionForm A P v X ∧
      (∀ u, D (quaternionic u) = quaternionic (D u)) ∧
      (∀ u w, spinorHermitian (D u) w + spinorHermitian u (D w) = 0) ∧
      Matrix.trace (LinearMap.toMatrix' D.toLinearMap) = 0 ∧
      Matrix.trace (chirality * LinearMap.toMatrix' D.toLinearMap) = 0 := by
  let A := IndexTheory.Index.chartConnectionForm s.spinConnection (s.spinorConnectionChart a) f
  let Q := quaternionicRealContinuousLinearMap
  let B := spinorHermitianRealCLM
  have hs := s.spinor_transport_frame_symmetries a hf he hW R hH hQ P hcoord
  filter_upwards [hs.eventually_nhds, hP.eventually (by simp),
    hf.preimage_mem_nhds ((s.spinorConnectionChart a).open_baseSet.mem_nhds he)]
      with v hsym hPv hv
  intro X
  have hAQ (Y : V) (u : S) : A v Y (Q u) = Q (A v Y u) :=
    s.spinConnection_connectionForm_quaternionic a (f v) hv _ u
  have hAB (Y : V) (u w : S) : B (A v Y u) w + B u (A v Y w) = 0 :=
    s.spinConnection_connectionForm_hermitian a (f v) hv _ u w
  have hgQ (u : S) : gaugeTransformConnectionForm A P v X (quaternionic u) =
      quaternionic (gaugeTransformConnectionForm A P v X u) :=
    gaugeTransformConnectionForm_commutes (hPv.differentiableAt (by simp)) Q Q
      (hsym.mono (fun y hy => hy.2)) hAQ X u
  have hgH (u w : S) : spinorHermitian (gaugeTransformConnectionForm A P v X u) w +
      spinorHermitian u (gaugeTransformConnectionForm A P v X w) = 0 :=
    gaugeTransformConnectionForm_bilinear (hPv.differentiableAt (by simp)) B B
      (hsym.mono (fun y hy => hy.1)) hAB X u w
  obtain ⟨D, hD, _⟩ := existsUnique_complex_of_skewHermitian
    (gaugeTransformConnectionForm A P v X) hgH
  have hval (u : S) : D u = gaugeTransformConnectionForm A P v X u :=
    congrArg (fun T : S →L[ℝ] S => T u) hD
  have hDQ (u : S) : D (quaternionic u) = quaternionic (D u) := by
    rw [hval, hval]
    exact hgQ u
  have hDH (u w : S) : spinorHermitian (D u) w + spinorHermitian u (D w) = 0 := by
    rw [hval, hval]
    exact hgH u w
  exact ⟨D, hD, hDQ, hDH, trace_toMatrix_eq_zero_of_quaternionic_of_skewHermitian D hDQ hDH⟩

end Smoothability.TangentSpinLift
