/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorDiracRegularity
public import Smoothability.Topology.TangentSpinConnectionClifford
public import Smoothability.Topology.VectorChartDerivative

/-! # Actual selected-chart coordinates of the original Dirac operator -/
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
local instance chartAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance chartRealSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance chartComplexSMul (x : M) : ContinuousSMul ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℂ S)
local instance chartBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance chartRealVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance chartComplexVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle
local instance chartSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance chartMem (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance

/-- Native differentiability gives differentiability of the actual selected-chart coordinates. -/
theorem mdifferentiableAt_spinorConnectionChart (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (ψ y)) x) :
    MDifferentiableAt I 𝓘(ℝ, S)
      (fun y => (s.spinorConnectionChart a).continuousLinearMapAt ℝ y (ψ y)) x := by
  let e := s.spinorConnectionChart a
  apply ((e.mdifferentiableAt_section_iff I ψ hx).mp hψ).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hy (ψ y)

/-- The coordinate expression retains every original connection term. -/
theorem spinConnection_in_original_coordinates (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (ψ y)) x) (v : TangentSpace I x) :
    (s.spinorConnectionChart a).continuousLinearMapAt ℝ x (s.spinConnection ψ x v) =
      mvfderiv I (fun y => (s.spinorConnectionChart a).continuousLinearMapAt ℝ y (ψ y)) x v +
        s.smoothFrameLiftCover.spinConnectionLocal a x hx v
          ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x (ψ x)) := by
  rw [s.spinConnection_eq_inChart a x hx ψ hψ, s.spinConnectionInChart_apply a x hx ψ hψ v,
    Bundle.Trivialization.continuousLinearMapAt_symmL _ hx]

/-- The actual negative Clifford column becomes its fixed original matrix in these coordinates. -/
theorem spinorConnectionChart_clifford_frameColumn (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (i : Fin 4) (ψ : s.spinorCore.Fiber x) :
    (s.spinorConnectionChart a).continuousLinearMapAt ℝ x
      (s.tangentCliffordFiber x (s.smoothFrameLiftCover.frameColumn a i x) ψ) =
      (-Complex.I) • (symbol (Pi.single i 1) *ᵥ
        ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x ψ)) := by
  let e := s.spinorConnectionChart a
  have he (u : s.spinorCore.Fiber x) :
      e.continuousLinearMapAt ℝ x u = e.continuousLinearMapAt ℂ x u := by
    rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hx,
      Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ) e hx]
  have hcoord : (fun j => s.metric.inner x (s.smoothFrameLiftCover.frameColumn a j x)
      (s.smoothFrameLiftCover.frameColumn a i x)) = Pi.single i 1 := by
    funext j
    exact s.smoothFrameLiftCover.frameColumn_inner a x hx j i
  rw [s.tangentCliffordFiber_apply, he, map_smul, ← he,
    s.spinorConnectionChart_symbol a x hx, hcoord]

/-- The full original Dirac operator has its actual first-order selected-chart expression. -/
theorem spinorDirac_in_original_coordinates (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (ψ y)) x) :
    (s.spinorConnectionChart a).continuousLinearMapAt ℝ x (s.spinorDirac ψ x) =
      ∑ i : Fin 4, (-Complex.I) • (symbol (Pi.single i 1) *ᵥ
        (mvfderiv I (fun y => (s.spinorConnectionChart a).continuousLinearMapAt ℝ y (ψ y)) x
          (s.smoothFrameLiftCover.frameColumn a i x) +
        s.smoothFrameLiftCover.spinConnectionLocal a x hx
          (s.smoothFrameLiftCover.frameColumn a i x)
          ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x (ψ x)))) := by
  rw [s.spinorDirac_inChart a x hx, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [s.spinorConnectionChart_clifford_frameColumn a x hx,
    s.spinConnection_in_original_coordinates a x hx ψ hψ]

end Smoothability.TangentSpinLift
