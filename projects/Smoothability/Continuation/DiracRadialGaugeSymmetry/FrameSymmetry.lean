import Continuation.DiracRadialGaugeSymmetry.ChartPairing

/-! The symmetry germ of an actual spinor transport frame. -/

noncomputable section
open Bundle Filter Set TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology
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

variable {V : Type*} [TopologicalSpace V]

/-- A frame with the actual transport coordinate germ inherits the original Hermitian
and quaternionic identities near the point. The transport and chart maps stay fixed. -/
theorem spinor_transport_frame_symmetries (a : M) {f : V → M} {x : V}
    (hf : ContinuousAt f x) (he : f x ∈ s.smoothFrameLiftCover.cover a)
    {W : Set M} (hW : W ∈ 𝓝 (f x))
    (R : ∀ y, s.spinorCore.Fiber a →L[ℂ] s.spinorCore.Fiber y)
    (hH : ∀ y ∈ W, ∀ u v, s.spinorHermitianFiber y (R y u) (R y v) =
      s.spinorHermitianFiber a u v)
    (hQ : ∀ y ∈ W, ∀ u, R y (s.spinorQuaternionicFiber a u) =
      s.spinorQuaternionicFiber y (R y u))
    (P : V → S ≃L[ℝ] S)
    (hP : (fun v => (P v).toContinuousLinearMap) =ᶠ[𝓝 x]
      fun v => ((s.spinorConnectionChart a).continuousLinearMapAt ℝ (f v)).comp
        (((R (f v)).restrictScalars ℝ).comp ((s.spinorConnectionChart a).symmL ℝ a))) :
    ∀ᶠ v in 𝓝 x,
      (∀ u w, spinorHermitian (P v u) (P v w) = spinorHermitian u w) ∧
      ∀ u, P v (quaternionic u) = quaternionic (P v u) := by
  let e := s.spinorConnectionChart a
  have ha : a ∈ s.smoothFrameLiftCover.cover a := s.smoothFrameLiftCover.mem_cover a
  filter_upwards [hP, hf.preimage_mem_nhds (e.open_baseSet.mem_nhds he),
    hf.preimage_mem_nhds hW] with v hp hv hvW
  have hval (u : S) : P v u = e.continuousLinearMapAt ℝ (f v)
      (R (f v) (e.symmL ℝ a u)) := congrArg (fun T : S →L[ℝ] S => T u) hp
  constructor
  · intro u w
    rw [hval u, hval w, s.spinorConnectionChart_hermitian a (f v) hv,
      hH (f v) hvW, s.spinorConnectionChart_symm_hermitian a a ha]
  · intro u
    rw [hval, s.spinorConnectionChart_symm_quaternionic a a ha,
      hQ (f v) hvW, s.spinorConnectionChart_quaternionic a (f v) hv, hval]

end Smoothability.TangentSpinLift
