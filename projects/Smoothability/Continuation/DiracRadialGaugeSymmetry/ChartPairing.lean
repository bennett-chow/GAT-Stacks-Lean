import Continuation.DiracQuaternionicTransport.ChartQuaternionic

/-! Pairing compatibility of the original spinor charts in both directions. -/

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

/-- The actual spinor coordinate map preserves the original Hermitian pairing. -/
theorem spinorConnectionChart_hermitian (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (u v : s.spinorCore.Fiber x) :
    spinorHermitian ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x u)
      ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x v) =
      s.spinorHermitianFiber x u v := by
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hx,
    Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hx]
  exact s.spinorHermitianFiber_connectionChart a x hx u v

/-- The inverse actual spinor coordinate map preserves the same pairing. -/
theorem spinorConnectionChart_symm_hermitian (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (u v : S) :
    s.spinorHermitianFiber x ((s.spinorConnectionChart a).symmL ℝ x u)
      ((s.spinorConnectionChart a).symmL ℝ x v) = spinorHermitian u v := by
  rw [← s.spinorConnectionChart_hermitian a x hx,
    Bundle.Trivialization.continuousLinearMapAt_symmL _ hx,
    Bundle.Trivialization.continuousLinearMapAt_symmL _ hx]

end Smoothability.TangentSpinLift
