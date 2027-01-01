/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinConnectionDescent
public import TauCeti.Geometry.Manifold.VectorField.Regularity

/-! # Smooth regularity of the original descended spinor connection -/

public section
noncomputable section
open Bundle TauCeti TauCeti.Manifold
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
local notation "C" => S →L[ℂ] S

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

private theorem contMDiffOn_spinConnectionCoefficient_frameColumn (a : M) (k : Fin 4) :
    ContMDiffOn I 𝓘(ℝ, C) ∞ (fun x => s.spinConnectionCoefficient a x
      (s.smoothFrameLiftCover.frameColumn a k x)) (s.smoothFrameLiftCover.cover a) := by
  have h : ContMDiff I 𝓘(ℝ, C) ∞ (fun x : s.smoothFrameLiftCover.cover a =>
      s.spinConnectionCoefficient a x.val (s.smoothFrameLiftCover.frameColumn a k x.val)) := by
    apply (s.smoothFrameLiftCover.contMDiff_spinConnectionLocal_frameColumn a k).congr
    intro x
    rw [s.spinConnectionCoefficient_on a x.val x.property]
  intro x hx
  exact ((contMDiffAt_subtype_iff (I := I) (I' := 𝓘(ℝ, C))
    (f := fun y => s.spinConnectionCoefficient a y
      (s.smoothFrameLiftCover.frameColumn a k y))
    (x := (⟨x, hx⟩ : s.smoothFrameLiftCover.cover a))).mp (h ⟨x, hx⟩)).contMDiffWithinAt

/-- Smoothness on the original frame directions gives smoothness on every
original smooth tangent field by the actual metric frame expansion. -/
theorem contMDiffOn_spinConnectionCoefficient_apply (a : M) {U : Set M}
    (hU : U ⊆ s.smoothFrameLiftCover.cover a) (X : ∀ y, TangentSpace I y)
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => Bundle.TotalSpace.mk' F y (X y)) U) :
    ContMDiffOn I 𝓘(ℝ, C) ∞ (fun y => s.spinConnectionCoefficient a y (X y)) U := by
  have hm (k : Fin 4) : ContMDiffOn I 𝓘(ℝ) ∞
      (fun y => s.metric.inner y (s.smoothFrameLiftCover.frameColumn a k y) (X y)) U := by
    have h := s.metric.contMDiff.contMDiffOn.clm_bundle_apply₂
      ((s.smoothFrameLiftCover.contMDiffOn_frameColumn a k).mono hU) hX
    intro y hy
    exact (contMDiffWithinAt_totalSpace.mp (h y hy)).2
  have hsum : ContMDiffOn I 𝓘(ℝ, C) ∞ (fun y => ∑ k : Fin 4,
      s.metric.inner y (s.smoothFrameLiftCover.frameColumn a k y) (X y) •
        s.spinConnectionCoefficient a y (s.smoothFrameLiftCover.frameColumn a k y)) U := by
    apply contMDiffOn_finsetSum
    intro k _
    exact (hm k).smul ((s.contMDiffOn_spinConnectionCoefficient_frameColumn a k).mono hU)
  apply hsum.congr
  intro y hy
  exact (congrArg (s.spinConnectionCoefficient a y)
    (s.smoothFrameLiftCover.frameColumn_expansion a y (hU hy) (X y))).trans
      (by simp only [map_sum, map_smul])

private theorem contMDiffOn_spinorConnectionCoordinates (a : M) {U : Set M}
    (hU : IsOpen U) (hUa : U ⊆ s.smoothFrameLiftCover.cover a)
    (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => Bundle.TotalSpace.mk' S y (ψ y)) U) :
    ContMDiffOn I 𝓘(ℝ, S) ∞
      (fun y => (s.spinorConnectionChart a).continuousLinearMapAt ℝ y (ψ y)) U := by
  apply ((s.spinorConnectionChart a).contMDiffOn_section_iff hU hUa).mp hψ |>.congr
  intro y hy
  exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
    (s.spinorConnectionChart a) (hUa hy) (ψ y)

/-- The fixed-chart original derivative applied to an original smooth tangent
field is a smooth ORIGINAL spinor section on that open chart domain. -/
theorem contMDiffOn_spinConnectionInChart_apply (a : M) {U : Set M}
    (hU : IsOpen U) (hUa : U ⊆ s.smoothFrameLiftCover.cover a)
    (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => Bundle.TotalSpace.mk' S y (ψ y)) U)
    (X : ∀ y, TangentSpace I y)
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => Bundle.TotalSpace.mk' F y (X y)) U) :
    ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => Bundle.TotalSpace.mk' S y (s.spinConnectionInChart a ψ y (X y))) U := by
  let e := s.spinorConnectionChart a
  let q := fun y => e.continuousLinearMapAt ℝ y (ψ y)
  have hq := s.contMDiffOn_spinorConnectionCoordinates a hU hUa ψ hψ
  have hd := hq.contMDiffOn_mvfderiv_apply hU hX (by simp)
  have hΓ := s.contMDiffOn_spinConnectionCoefficient_apply a hUa X hX
  have hr : ContMDiffOn I 𝓘(ℝ, S →L[ℝ] S) ∞
      (fun y => (s.spinConnectionCoefficient a y (X y)).restrictScalars ℝ) U :=
    (ContinuousLinearMap.restrictScalarsL ℂ S S ℝ ℝ).contMDiff.comp_contMDiffOn hΓ
  have hs : ContMDiffOn I 𝓘(ℝ, S) ∞ (fun y => mvfderiv I q y (X y) +
      s.spinConnectionCoefficient a y (X y) (q y)) U := hd.add (hr.clm_apply hq)
  apply (e.contMDiffOn_section_iff hU hUa).mpr
  apply hs.congr
  intro y hy
  have hψy := ((hψ y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e (hUa hy),
    s.spinConnectionInChart_apply a y (hUa hy) ψ hψy (X y),
    Bundle.Trivialization.continuousLinearMapAt_symmL _ (hUa hy),
    s.spinConnectionCoefficient_on a y (hUa hy)]

/-- The descended original spinor connection is smooth as a HOM-BUNDLE section,
proved in fixed original charts rather than by smoothness of a varying chart choice. -/
theorem spinConnection_contMDiff :
    CovariantDerivative.ContMDiffCovariantDerivative s.spinConnection ∞ := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  constructor
  constructor
  intro ψ hψ
  have hψall : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => Bundle.TotalSpace.mk' S y (ψ y)) := by
    simpa using (contMDiffOn_univ.mp hψ)
  intro x _
  let e := trivializationAt F (TangentSpace I : M → Type) x
  let U := e.baseSet ∩ (s.smoothFrameLiftCover.cover x : Set M)
  have hU : IsOpen U := e.open_baseSet.inter (s.smoothFrameLiftCover.cover x).isOpen
  have hx : x ∈ U := ⟨FiberBundle.mem_baseSet_trivializationAt F (TangentSpace I) x,
    s.smoothFrameLiftCover.mem_cover x⟩
  have hUa : U ⊆ s.smoothFrameLiftCover.cover x := fun _ hy => hy.2
  have heval (j : Fin (Module.finrank ℝ F)) :
      ContMDiffOn I (I.prod 𝓘(ℝ, S)) ∞ (fun y => Bundle.TotalSpace.mk' S y
        (s.spinConnectionInChart x ψ y (e.localFrame (Module.finBasis ℝ F) j y))) U :=
    s.contMDiffOn_spinConnectionInChart_apply x hU hUa ψ hψall.contMDiffOn _
      ((e.contMDiffOn_localFrame_baseSet (I := I) ∞ (Module.finBasis ℝ F) j).mono
        (fun _ hy => hy.1))
  have hhom := contMDiffOn_hom_of_localFrame (I := I) (n := ∞) (u := U)
    (e := e) (e' := s.spinorConnectionChart x) (Module.finBasis ℝ F)
    (fun _ hy => ⟨hy.1, hy.2⟩) (A := fun y => s.spinConnectionInChart x ψ y) heval
  have heq : (fun y => Bundle.TotalSpace.mk' (F →L[ℝ] S) y (s.spinConnection ψ y)) =ᶠ[𝓝 x]
      (fun y => Bundle.TotalSpace.mk' (F →L[ℝ] S) y (s.spinConnectionInChart x ψ y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact congrArg (Bundle.TotalSpace.mk' (F →L[ℝ] S) y)
      (s.spinConnection_eq_inChart x y hy.2 ψ ((hψall y).mdifferentiableAt (by simp)))
  exact ((hhom.contMDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq heq).contMDiffWithinAt

end Smoothability.TangentSpinLift
