/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Analysis.Calculus.FDeriv.Const

/-! # Smooth scalar zero extension from an original interior chart

The scalar support argument follows the pinned TauCeti differential-form
support/regularity proof, without adding a differential-form encoding.
-/

public section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace Smoothability

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Zero extension retains support inside the actual compact coordinate image. -/
theorem tsupport_chart_zeroExtension_subset (a : M) (f : M → ℝ)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ (extChartAt I a).source) :
    tsupport ((extChartAt I a).target.indicator (f ∘ (extChartAt I a).symm)) ⊆
      (extChartAt I a) '' tsupport f := by
  classical
  have hK := hc.image_of_continuousOn ((continuousOn_extChartAt a).mono hs)
  apply closure_minimal _ hK.isClosed
  intro z hz
  have ht : z ∈ (extChartAt I a).target := by
    by_contra ht
    exact hz (indicator_of_notMem ht _)
  refine ⟨(extChartAt I a).symm z, ?_, (extChartAt I a).right_inv ht⟩
  apply subset_tsupport f
  intro hzero
  apply hz
  rw [indicator_of_mem ht]
  exact hzero

/-- On the actual target of a chart of a boundaryless manifold, the zero
extension agrees with the original pullback on a full neighborhood. -/
theorem chart_zeroExtension_eventuallyEq [IsManifold I 1 M]
    [BoundarylessManifold I M] (a : M) (f : M → ℝ) {y : F}
    (hy : y ∈ (extChartAt I a).target) :
    (extChartAt I a).target.indicator (f ∘ (extChartAt I a).symm) =ᶠ[nhds y]
      f ∘ (extChartAt I a).symm := by
  have ht := TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
    (I := I) (k := 1) one_ne_zero a ((extChartAt I a).map_target hy)
    BoundarylessManifold.isInteriorPoint
  rw [(extChartAt I a).right_inv hy] at ht
  filter_upwards [ht] with z hz
  exact indicator_of_mem hz _

/-- Local C1 regularity and compact support inside a chart of the original
boundaryless manifold give a globally C1, compactly supported scalar zero extension. -/
theorem contDiff_hasCompactSupport_chart_zeroExtension [IsManifold I 1 M]
    [BoundarylessManifold I M] (a : M) (f : M → ℝ)
    (hf : ContMDiffOn I 𝓘(ℝ) 1 f (extChartAt I a).source)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ (extChartAt I a).source) :
    ContDiff ℝ 1 ((extChartAt I a).target.indicator (f ∘ (extChartAt I a).symm)) ∧
      HasCompactSupport ((extChartAt I a).target.indicator (f ∘ (extChartAt I a).symm)) := by
  classical
  let χ := extChartAt I a
  let q := χ.target.indicator (f ∘ χ.symm)
  have hsupport : tsupport q ⊆ χ '' tsupport f := tsupport_chart_zeroExtension_subset a f hc hs
  have hqc : HasCompactSupport q :=
    (hc.image_of_continuousOn ((continuousOn_extChartAt a).mono hs)).of_isClosed_subset
      (isClosed_tsupport q) hsupport
  refine ⟨contDiff_iff_contDiffAt.mpr (fun y => ?_), hqc⟩
  by_cases hy : y ∈ tsupport q
  · obtain ⟨x, hx, rfl⟩ := hsupport hy
    have htarget := TauCeti.ModelWithCorners.extChartAt_target_mem_nhds_of_isInteriorPoint
      (I := I) (k := 1) one_ne_zero a (hs hx) BoundarylessManifold.isInteriorPoint
    have hopen : IsOpen (extChartAt I a).source := by
      simpa only [extChartAt_source] using (chartAt H a).open_source
    have hsource : (extChartAt I a).source ∈ nhds x := hopen.mem_nhds (hs hx)
    have hInv := (contMDiffWithinAt_extChartAt_symm_target (I := I) (n := 1)
      a (χ.map_source (hs hx))).contMDiffAt htarget
    have hfx := hf.contMDiffAt hsource
    have hfx' : ContMDiffAt I 𝓘(ℝ) 1 f (χ.symm (χ x)) := by
      rw [χ.left_inv (hs hx)]
      exact hfx
    have hp : ContDiffAt ℝ 1 (f ∘ χ.symm) (χ x) :=
      contMDiffAt_iff_contDiffAt.mp (hfx'.comp (χ x) hInv)
    have he : q =ᶠ[nhds (χ x)] f ∘ χ.symm := by
      filter_upwards [htarget] with z hz
      exact indicator_of_mem hz _
    exact hp.congr_of_eventuallyEq he
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hy)

end Smoothability
