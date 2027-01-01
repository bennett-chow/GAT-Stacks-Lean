/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentDiracCoordinates

/-! # The actual first-order Dirac operator on original model-coordinate functions -/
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
local instance coordinateOperatorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance coordinateOperatorRealSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance coordinateOperatorComplexSMul (x : M) : ContinuousSMul ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℂ S)
local instance coordinateOperatorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance coordinateOperatorRealVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance coordinateOperatorComplexVector : VectorBundle ℂ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_vectorBundle
local instance coordinateOperatorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance coordinateOperatorMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance

/-- The literal original selected-chart first-order expression. Its tangent
vectors, connection coefficients and negative Clifford matrices are the actual
ones already constructed from the same principal Spin lift. Statements using
this total function retain the genuine inverse-chart and interior hypotheses. -/
@[expose] def spinorDiracChartOperator (a b : M) (φ : F → S) (y : F) : S :=
  let x := (extChartAt I a).symm y
  ∑ i : Fin 4, (-Complex.I) • (symbol (Pi.single i 1) *ᵥ
    (fderiv ℝ φ y ((trivializationAt F (TangentSpace I) a).continuousLinearMapAt ℝ x
      (s.smoothFrameLiftCover.frameColumn b i x)) +
      s.spinConnectionCoefficient b x (s.smoothFrameLiftCover.frameColumn b i x) (φ y)))

/-- This is the SAME original Dirac operator on every native smooth section,
expressed through the actual base chart and selected principal spinor chart. -/
theorem spinorDiracChartOperator_native (a b x : M)
    (ha : x ∈ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : x ∈ s.smoothFrameLiftCover.cover b) (hInt : I.IsInteriorPoint x)
    (ψ : ContMDiffSection I S ∞ s.spinorCore.Fiber) :
    (s.spinorConnectionChart b).continuousLinearMapAt ℝ x (s.spinorDirac ψ x) =
      s.spinorDiracChartOperator a b
        ((fun z => (s.spinorConnectionChart b).continuousLinearMapAt ℝ z (ψ z)) ∘
          (extChartAt I a).symm) (extChartAt I a x) := by
  have hx : x ∈ (extChartAt I a).source := by
    simpa only [extChartAt_source, TangentBundle.trivializationAt_baseSet] using ha
  have hψ := (ψ.contMDiff x).mdifferentiableAt (by simp)
  have hq := s.mdifferentiableAt_spinorConnectionChart b x hb ψ hψ
  rw [s.spinorDirac_in_original_coordinates b x hb ψ hψ]
  dsimp only [spinorDiracChartOperator]
  rw [(extChartAt I a).left_inv hx]
  simp only [Function.comp_apply]
  rw [(extChartAt I a).left_inv hx]
  apply Finset.sum_congr rfl
  intro i _
  rw [s.spinConnectionCoefficient_on b x hb,
    mvfderiv_eq_fderiv_chart_apply a x ha hInt _ hq]

/-- A native zero germ gives zero for the ACTUAL global Dirac operator at the
point. This is locality of the existing covariant derivative, not a new support
or derivative axiom. -/
theorem spinorDirac_eq_zero_of_eventuallyEq_zero
    (ψ : ContMDiffSection I S ∞ s.spinorCore.Fiber) (x : M)
    (hzero : (fun y => ψ y) =ᶠ[𝓝 x] (fun y => (0 : s.spinorCore.Fiber y))) :
    s.spinorDirac ψ x = 0 := by
  have hzreg : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (0 : s.spinorCore.Fiber y)) x :=
    ((contMDiff_zeroSection (n := ∞) ℝ s.spinorCore.Fiber) x).mdifferentiableAt (by simp)
  have hconn := s.spinConnection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((ψ.contMDiff x).mdifferentiableAt (by simp)) hzreg Filter.univ_mem hzero
  have hz := s.spinConnection.isCovariantDerivativeOnUniv.zero (x := x)
  have hc : s.spinConnection ψ x = 0 := hconn.trans hz
  simp only [spinorDirac, hc]
  apply Finset.sum_eq_zero
  intro i _
  exact map_zero _

end Smoothability.TangentSpinLift
