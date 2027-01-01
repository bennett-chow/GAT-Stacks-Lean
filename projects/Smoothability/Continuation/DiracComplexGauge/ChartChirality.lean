module

public import Smoothability.Topology.TangentSpinConnectionChirality
import all Smoothability.Topology.TangentSpinConnectionChirality
public import Smoothability.LinearAlgebra.PositiveSpinChiralCoordinates

/-! Chirality in the actual original spinor chart and its inverse. -/
public section
noncomputable section
open Bundle TauCeti TauCeti.Manifold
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

private theorem projection_difference (w : S) :
    (positiveChiralProjection w : S) - (negativeChiralProjection w : S) = chirality *ᵥ w := by
  rw [positiveChiralProjection_coe, negativeChiralProjection_coe, chirality_mulVec]
  ext i
  fin_cases i <;> simp

/-- The original spinor chart intertwines the original chirality, on its actual domain. -/
theorem spinorConnectionChart_chirality (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (w : s.spinorCore.Fiber x) :
    (s.spinorConnectionChart a).continuousLinearMapAt ℝ x (chirality *ᵥ w) =
      chirality *ᵥ ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x w) := by
  have hp := s.spinorConnectionChart_positiveProjection a x hx w
  have hn := s.spinorConnectionChart_negativeProjection a x hx w
  have hf : id (α := s.spinorCore.Fiber x)
      (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨x, w⟩)).2 -
      id (α := s.spinorCore.Fiber x)
        (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨x, w⟩)).2 =
        chirality *ᵥ w := projection_difference w
  rw [← hf, map_sub]
  exact (congrArg₂ (fun u v : S => u - v) hp hn).trans (projection_difference _)

/-- The inverse actual spinor chart intertwines the same chirality. -/
theorem spinorConnectionChart_symm_chirality (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (w : S) :
    (s.spinorConnectionChart a).symmL ℝ x (chirality *ᵥ w) =
      chirality *ᵥ ((s.spinorConnectionChart a).symmL ℝ x w) := by
  have h := s.spinorConnectionChart_chirality a x hx
    ((s.spinorConnectionChart a).symmL ℝ x w)
  rw [Bundle.Trivialization.continuousLinearMapAt_symmL _ hx] at h
  exact (congrArg ((s.spinorConnectionChart a).symmL ℝ x) h.symm).trans
    ((s.spinorConnectionChart a).symmL_continuousLinearMapAt hx _)

end Smoothability.TangentSpinLift
