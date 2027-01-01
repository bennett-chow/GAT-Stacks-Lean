/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorCoordinateTest
public import Smoothability.Topology.TangentDiracChartOperator

/-! # Actual Dirac equations and support of native coordinate tests -/

public section
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)

local instance diracTestAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance diracTestSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance diracTestBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance diracTestVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance diracTestSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance diracTestMem (a : M) :
    MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance

/-- A genuine compact model test lifts to the ORIGINAL native bundle, with
both original section and original Dirac image supported in the compact inverse
image, and its Dirac coordinates are the actual model operator on the whole
genuine open test domain. -/
theorem exists_spinorSection_of_compact_coordinates_with_dirac
    (a b : M) (Ω : TopologicalSpace.Opens F)
    (hΩ : (Ω : Set F) ⊆ interior (extChartAt I a).target)
    (hb : ∀ y ∈ (Ω : Set F),
      (extChartAt I a).symm y ∈ s.smoothFrameLiftCover.cover b)
    (φ : F → S) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) :
    ∃ ψ : ContMDiffSection I S ∞ s.spinorCore.Fiber,
      (∀ x ∈ (extChartAt I a).source,
        (s.spinorConnectionChart b).continuousLinearMapAt ℝ x (ψ x) =
          φ (extChartAt I a x)) ∧
      (∀ x, x ∉ (extChartAt I a).symm '' tsupport φ →
        ψ x = 0 ∧ s.spinorDirac ψ x = 0) ∧
      ∀ y ∈ (Ω : Set F),
        (s.spinorConnectionChart b).continuousLinearMapAt ℝ ((extChartAt I a).symm y)
          (s.spinorDirac ψ ((extChartAt I a).symm y)) =
          s.spinorDiracChartOperator a b φ y := by
  let χ := extChartAt I a
  have ht : tsupport φ ⊆ χ.target := hs.trans (hΩ.trans interior_subset)
  obtain ⟨ψ, hψ, hout⟩ := s.exists_spinorSection_of_compact_coordinates a b φ hφ hc
    ht (fun y hy => hb y (hs hy))
  have hC : IsCompact (χ.symm '' tsupport φ) :=
    hc.isCompact.image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) a).mono ht)
  refine ⟨ψ, hψ, ?_, ?_⟩
  · intro x hx
    refine ⟨hout x hx, s.spinorDirac_eq_zero_of_eventuallyEq_zero ψ x ?_⟩
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hx] with z hz
    exact hout z hz
  · intro y hy
    have hyt : y ∈ χ.target := interior_subset (hΩ hy)
    have hxs : χ.symm y ∈ χ.source := χ.map_target hyt
    have hxa : χ.symm y ∈ (chartAt H a).source := by
      simpa only [χ, extChartAt_source] using hxs
    have hta : χ.symm y ∈ (trivializationAt F (TangentSpace I) a).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hxa
    have hi : I.IsInteriorPoint (χ.symm y) := by
      apply (I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero
        (chart_mem_atlas H a) hxa).mpr
      change χ (χ.symm y) ∈ interior χ.target
      rw [χ.right_inv hyt]
      exact hΩ hy
    let f := (fun x => (s.spinorConnectionChart b).continuousLinearMapAt ℝ x (ψ x)) ∘ χ.symm
    have he (z : F) (hz : z ∈ (Ω : Set F)) : f z = φ z := by
      have hzt : z ∈ χ.target := interior_subset (hΩ hz)
      change (s.spinorConnectionChart b).continuousLinearMapAt ℝ (χ.symm z) (ψ (χ.symm z)) = _
      rw [hψ (χ.symm z) (χ.map_target hzt), χ.right_inv hzt]
    have hgerm : f =ᶠ[𝓝 y] φ :=
      Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hy) he
    have hd : fderiv ℝ f y = fderiv ℝ φ y := hgerm.fderiv_eq
    have hnative := s.spinorDiracChartOperator_native a b (χ.symm y) hta (hb y hy) hi ψ
    change (s.spinorConnectionChart b).continuousLinearMapAt ℝ (χ.symm y)
      (s.spinorDirac ψ (χ.symm y)) = s.spinorDiracChartOperator a b f (χ (χ.symm y)) at hnative
    rw [χ.right_inv hyt] at hnative
    refine hnative.trans ?_
    simp only [spinorDiracChartOperator, hd, he y hy]

end Smoothability.TangentSpinLift
