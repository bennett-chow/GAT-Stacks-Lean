import Continuation.DiracAlongCurve.SpinorConnectionForm
import Smoothability.Topology.TangentSpinConnectionQuaternionic

/-! Quaternionic symmetry in the actual spinor charts, in both directions. -/

noncomputable section
open Bundle TauCeti TauCeti.Manifold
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

/-- The original spinor chart intertwines the actual quaternionic actions. -/
theorem spinorConnectionChart_quaternionic (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (w : s.spinorCore.Fiber x) :
    (s.spinorConnectionChart a).continuousLinearMapAt ℝ x (s.spinorQuaternionicFiber x w) =
      quaternionic ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x w) := by
  have h := congrArg Prod.snd (cechRepresentationTrivializationOfSection_map
    s.cover s.spinTransitions s.spinCocycle s.isCover spinLinearRepresentation
    spinLinearRepresentation (s.smoothFrameLiftCover.cover a)
    (s.smoothFrameLiftCover.localSection a) (s.smoothFrameLiftCover.localSection_proj a)
    s.spinorQuaternionic quaternionic
    (fun z v => s.spinorQuaternionic_evaluation (s.smoothFrameLiftCover.localSection a z) v)
    (⟨x, w⟩ : s.spinorCore.TotalSpace) hx)
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hx,
    Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hx]
  exact h

/-- The inverse original spinor chart intertwines the same actions. -/
theorem spinorConnectionChart_symm_quaternionic (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (w : S) :
    (s.spinorConnectionChart a).symmL ℝ x (quaternionic w) =
      s.spinorQuaternionicFiber x ((s.spinorConnectionChart a).symmL ℝ x w) := by
  have h := s.spinorConnectionChart_quaternionic a x hx
    ((s.spinorConnectionChart a).symmL ℝ x w)
  rw [Bundle.Trivialization.continuousLinearMapAt_symmL _ hx] at h
  exact (congrArg ((s.spinorConnectionChart a).symmL ℝ x) h.symm).trans
    ((s.spinorConnectionChart a).symmL_continuousLinearMapAt hx _)

/-- The original connection form commutes with quaternionic symmetry in every
original spinor chart containing the point. -/
theorem spinConnection_connectionForm_quaternionic (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (X : TangentSpace I x) (v : S) :
    s.spinConnection.connectionForm (s.spinorConnectionChart a) x X (quaternionic v) =
      quaternionic (s.spinConnection.connectionForm (s.spinorConnectionChart a) x X v) := by
  rw [s.spinConnection_connectionForm a x hx X (quaternionic v),
    s.spinConnection_connectionForm a x hx X v]
  exact s.smoothFrameLiftCover.spinConnectionLocal_quaternionic a x hx X v

end Smoothability.TangentSpinLift
