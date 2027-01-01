module

public import Smoothability.Topology.TangentSpinConnectionComplex
import all Smoothability.Topology.TangentSpinConnectionComplex
public import Smoothability.LinearAlgebra.PositiveSpinChiralCoordinates

/-! Complex realization of the same original transport frame and inverse. -/
public section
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

attribute [local instance]
  instIsTopologicalAddGroupFiberComplexForallFinOfNatNatIndexSpinorCore_4
  instContinuousSMulRealFiberComplexForallFinOfNatNatIndexSpinorCore_4
  instFiberBundleForallFinOfNatNatComplexFiberIndexSpinorCore_4
  instVectorBundleRealForallFinOfNatNatComplexFiberIndexSpinorCore_4
  instContMDiffVectorBundleSomeENatTopRealForallFinOfNatNatComplexFiberIndexSpinorCore_4
  instMemTrivializationAtlasForallFinOfNatNatComplexFiberIndexSpinorCoreSpinorConnectionChart_4

/-- A frame given by actual complex transport and original spinor charts is the scalar
restriction of a complex equivalence. Both directions retain exactly the supplied frame. -/
theorem spinor_transport_frame_exists_complex {V : Type*} [TopologicalSpace V]
    (p : M) {f : V → M} {x : V} (hf : ContinuousAt f x)
    (he : f x ∈ s.smoothFrameLiftCover.cover p)
    (R : ∀ y, s.spinorCore.Fiber p →L[ℂ] s.spinorCore.Fiber y)
    (P : V → S ≃L[ℝ] S)
    (hcoord : (fun v => (P v).toContinuousLinearMap) =ᶠ[𝓝 x]
      (fun v => ((s.spinorConnectionChart p).continuousLinearMapAt ℝ (f v)).comp
        (((R (f v)).restrictScalars ℝ).comp ((s.spinorConnectionChart p).symmL ℝ p)))) :
    ∀ᶠ v in 𝓝 x, ∃ Q : S ≃L[ℂ] S,
      Q.restrictScalars ℝ = P v ∧ Q.symm.restrictScalars ℝ = (P v).symm := by
  let e := s.spinorConnectionChart p
  have hevent : ∀ᶠ v in 𝓝 x, f v ∈ e.baseSet :=
    hf.preimage_mem_nhds (e.open_baseSet.mem_nhds he)
  filter_upwards [hcoord, hevent] with v hv hev
  have hval (u : S) : P v u = e.continuousLinearMapAt ℝ (f v)
      (R (f v) (e.symmL ℝ p u)) :=
    congrArg (fun T : S →L[ℝ] S => T u) hv
  have hsmul (z : ℂ) (u : S) : P v (z • u) = z • P v u := by
    exact (hval (z • u)).trans
      ((congrArg (fun w : s.spinorCore.Fiber p =>
        e.continuousLinearMapAt ℝ (f v) (R (f v) w))
        (s.spinorConnectionChart_symm_complex_smul p p
          (s.smoothFrameLiftCover.mem_cover p) z u)).trans
        ((congrArg (e.continuousLinearMapAt ℝ (f v))
          ((R (f v)).map_smul z (e.symmL ℝ p u))).trans
          ((s.spinorConnectionChart_complex_smul p (f v) hev z
            (R (f v) (e.symmL ℝ p u))).trans
            (congrArg (fun w : S => z • w) (hval u).symm))))
  let Q : S ≃L[ℂ] S :=
    { (P v).toEquiv with
      map_add' := (P v).map_add
      map_smul' := hsmul
      continuous_toFun := (P v).continuous
      continuous_invFun := (P v).symm.continuous }
  refine ⟨Q, ?_, ?_⟩ <;> ext u <;> rfl

end Smoothability.TangentSpinLift
