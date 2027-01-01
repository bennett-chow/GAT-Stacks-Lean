/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinConnectionRegularity
public import Smoothability.Topology.TangentSmoothSpinorMaps

/-! # Parallel original quaternionic symmetry for the actual spinor connection -/

public section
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

local instance (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance

private theorem spinorConnectionChart_quaternionic (a x : M)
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

private theorem spinorConnectionChart_symm_quaternionic (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (w : S) :
    (s.spinorConnectionChart a).symmL ℝ x (quaternionic w) =
      s.spinorQuaternionicFiber x ((s.spinorConnectionChart a).symmL ℝ x w) := by
  have h := s.spinorConnectionChart_quaternionic a x hx
    ((s.spinorConnectionChart a).symmL ℝ x w)
  rw [Bundle.Trivialization.continuousLinearMapAt_symmL _ hx] at h
  exact (congrArg ((s.spinorConnectionChart a).symmL ℝ x) h.symm).trans
    ((s.spinorConnectionChart a).symmL_continuousLinearMapAt hx _)

/-- The original quaternionic symmetry is parallel for the actual descended
connection. Its section differentiability follows from the same smooth original map. -/
theorem spinConnection_quaternionic (x : M) (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => Bundle.TotalSpace.mk' S y (ψ y)) x) (v : TangentSpace I x) :
    s.spinConnection (fun y => s.spinorQuaternionicFiber y (ψ y)) x v =
      s.spinorQuaternionicFiber x (s.spinConnection ψ x v) := by
  let e := s.spinorConnectionChart x
  have hx := s.smoothFrameLiftCover.mem_cover x
  let q := fun y => e.continuousLinearMapAt ℝ y (ψ y)
  let qJ := fun y => e.continuousLinearMapAt ℝ y (s.spinorQuaternionicFiber y (ψ y))
  have hJψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => Bundle.TotalSpace.mk' S y (s.spinorQuaternionicFiber y (ψ y))) x :=
    (s.contMDiff_spinorQuaternionic.mdifferentiableAt (by simp)).comp x hψ
  have hq : MDifferentiableAt I 𝓘(ℝ, S) q x := by
    apply ((e.mdifferentiableAt_section_iff I ψ hx).mp hψ).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hy (ψ y)
  have heq : qJ =ᶠ[𝓝 x] fun y => quaternionicRealContinuousLinearMap (q y) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact s.spinorConnectionChart_quaternionic x y hy (ψ y)
  have hcomp : HasMFDerivAt I 𝓘(ℝ, S)
      (fun y => quaternionicRealContinuousLinearMap (q y)) x
      (quaternionicRealContinuousLinearMap.comp (mvfderiv I q x)) :=
    HasMFDerivAt.comp (x := x) (f := q) (g := quaternionicRealContinuousLinearMap)
      (g' := quaternionicRealContinuousLinearMap)
      (ContinuousLinearMap.hasMFDerivAt quaternionicRealContinuousLinearMap) hq.hasMFDerivAt
  have hd : mvfderiv I qJ x v = quaternionic (mvfderiv I q x v) := by
    rw [mvfderiv_apply_eq_mfderiv_apply, (hcomp.congr_of_eventuallyEq heq).mfderiv]
    rfl
  rw [s.spinConnection_eq_inChart x x hx _ hJψ, s.spinConnection_eq_inChart x x hx ψ hψ,
    s.spinConnectionInChart_apply x x hx _ hJψ v, s.spinConnectionInChart_apply x x hx ψ hψ v]
  change e.symmL ℝ x (mvfderiv I qJ x v +
      s.smoothFrameLiftCover.spinConnectionLocal x x hx v (qJ x)) =
    s.spinorQuaternionicFiber x (e.symmL ℝ x (mvfderiv I q x v +
      s.smoothFrameLiftCover.spinConnectionLocal x x hx v (q x)))
  have hqx : qJ x = quaternionic (q x) := s.spinorConnectionChart_quaternionic x x hx (ψ x)
  rw [hd, hqx, s.smoothFrameLiftCover.spinConnectionLocal_quaternionic,
    ← map_add quaternionic, s.spinorConnectionChart_symm_quaternionic x x hx]

end Smoothability.TangentSpinLift
