/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentDiracCoordinates
public import TauCeti.Geometry.Manifold.ExtChartAt
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Genuine smooth coordinate representatives and their local L2 membership -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory Set
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)
local instance coordinateRegularityAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance coordinateRegularitySMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance coordinateRegularityBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance coordinateRegularityVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance coordinateRegularitySmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance coordinateRegularityMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- Ordinary coordinate smoothness is derived only at interior points of the
actual chart target and inside the original selected spinor chart. -/
theorem contDiffAt_spinorConnectionChart_comp_symm (a b : M) (y : F)
    (hy : y ∈ interior (extChartAt I a).target)
    (hb : (extChartAt I a).symm y ∈ s.smoothFrameLiftCover.cover b)
    (ψ : ∀ x, s.spinorCore.Fiber x)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun x => TotalSpace.mk' S x (ψ x))) :
    ContDiffAt ℝ ∞ ((fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x (ψ x)) ∘
      (extChartAt I a).symm) y := by
  let e := s.spinorConnectionChart b
  have hq : ContMDiffAt I 𝓘(ℝ, S) ∞
      (fun x => e.continuousLinearMapAt ℝ x (ψ x)) ((extChartAt I a).symm y) := by
    apply ((e.contMDiffAt_section_iff hb).mp (hψ _)).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hb] with x hx
    exact Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hx (ψ x)
  have hinv := ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) a) y
    (interior_subset hy)).contMDiffAt (mem_interior_iff_mem_nhds.mp hy)
  exact (hq.comp y hinv).contDiffAt

/-- Both actual coordinate values and their ordinary derivatives are in L2
on every compact genuine chart overlap. The original Pi norm is retained. -/
theorem memLp_two_spinorConnectionChart_comp_symm (a b : M) (K : Set M)
    (hK : IsCompact K) (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (hInt : ∀ x ∈ K, I.IsInteriorPoint x)
    (ψ : ∀ x, s.spinorCore.Fiber x)
    (hψ : ContMDiff I (I.prod 𝓘(ℝ, S)) ∞ (fun x => TotalSpace.mk' S x (ψ x))) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let f := (fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x (ψ x)) ∘
      (extChartAt I a).symm
    MemLp f 2 ((Module.finBasis ℝ F).addHaar.restrict ((extChartAt I a) '' K)) ∧
      MemLp (fderiv ℝ f) 2 ((Module.finBasis ℝ F).addHaar.restrict ((extChartAt I a) '' K)) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let χ := extChartAt I a
  let f := (fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x (ψ x)) ∘ χ.symm
  have hs : K ⊆ (chartAt H a).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using ha
  have hsχ : K ⊆ χ.source := by
    change K ⊆ (extChartAt I a).source
    simpa only [extChartAt_source] using hs
  have himage : IsCompact (χ '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt (I := I) a).mono hsχ)
  have hf (y : F) (hy : y ∈ χ '' K) : ContDiffAt ℝ ∞ f y := by
    rcases hy with ⟨x, hx, rfl⟩
    have hi : χ x ∈ interior χ.target :=
      (I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero
        (chart_mem_atlas H a) (hs hx)).mp (hInt x hx)
    apply s.contDiffAt_spinorConnectionChart_comp_symm a b (χ x) hi _ ψ hψ
    rw [χ.left_inv (hsχ hx)]
    exact hb hx
  have hc : ContinuousOn f (χ '' K) := fun y hy => (hf y hy).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fderiv ℝ f) (χ '' K) :=
    fun y hy => ((hf y hy).continuousAt_fderiv (by simp)).continuousWithinAt
  constructor
  · apply (memLp_two_iff_integrable_sq_norm
      (hc.aestronglyMeasurable himage.isClosed.measurableSet)).mpr
    exact (hc.norm.pow 2).integrableOn_compact himage
  · apply (memLp_two_iff_integrable_sq_norm
      (hd.aestronglyMeasurable himage.isClosed.measurableSet)).mpr
    exact (hd.norm.pow 2).integrableOn_compact himage

end Smoothability.TangentSpinLift
