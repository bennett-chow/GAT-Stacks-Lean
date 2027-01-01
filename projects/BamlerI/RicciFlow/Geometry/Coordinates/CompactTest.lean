/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Coordinates.Fields.Scalar
import DifferentialGeometry.Analysis.Calculus.ContDiff.Support

/-!
# Compactly supported coordinate representatives of smooth tests

A smooth compactly supported test lying in one chart has a smooth compactly
supported representative in the model space, with the same parameter support.
The representative is extended by zero outside the chart target. Its topological
support is contained in the compact chart image of the original support.

Neither finite dimensionality nor Hausdorffness of the source manifold is used.
-/

set_option autoImplicit false
noncomputable section
open Filter Set Manifold
open DifferentialGeometry.Tensor.Coordinates
open scoped ContDiff Manifold Topology
namespace RicciFlow.Geometry.Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Extend the coordinate expression of a compact smooth test by zero.
The time or other normed parameter is preserved, as is its specified support set. -/
theorem exists_contDiff_compact_chart_representative
    (a : M) {u : P × M → ℝ}
    (hu : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ u)
    (huc : HasCompactSupport u) {s : Set P}
    (hus : tsupport u ⊆ s ×ˢ (extChartAt I a).source) :
    ∃ φ : P × E → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ s ×ˢ (extChartAt I a).target ∧
      ∀ t y, y ∈ (extChartAt I a).target → φ (t, y) = u (t, (extChartAt I a).symm y) := by
  classical
  let f : P × M → P × E := fun q => (q.1, extChartAt I a q.2)
  let K := f '' tsupport u
  have hf : ContinuousOn f (tsupport u) :=
    continuousOn_fst.prodMk ((continuousOn_extChartAt (I := I) a).comp continuousOn_snd
      (fun q hq => (hus hq).2))
  have hK : IsCompact K := huc.image_of_continuousOn hf
  let φ : P × E → ℝ := (univ ×ˢ (extChartAt I a).target).indicator
    (fun q => u (q.1, (extChartAt I a).symm q.2))
  have hφK : tsupport φ ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro q hq
    have hy : q.2 ∈ (extChartAt I a).target := by
      by_contra hn
      exact hq (by simp only [φ, indicator_of_notMem (show q ∉ univ ×ˢ (extChartAt I a).target
        from fun h => hn h.2)])
    have hx : (q.1, (extChartAt I a).symm q.2) ∈ tsupport u := by
      apply subset_tsupport
      simpa only [Function.mem_support, φ, indicator_of_mem
        (show q ∈ univ ×ˢ (extChartAt I a).target from ⟨mem_univ _, hy⟩)] using hq
    exact ⟨(q.1, (extChartAt I a).symm q.2), hx,
      by simp only [f, (extChartAt I a).right_inv hy, Prod.eta]⟩
  have hφs : tsupport φ ⊆ s ×ˢ (extChartAt I a).target := by
    intro q hq
    obtain ⟨z, hz, rfl⟩ := hφK hq
    exact ⟨(hus hz).1, (extChartAt I a).map_source (hus hz).2⟩
  refine ⟨φ, ?_, hK.of_isClosed_subset (isClosed_tsupport φ) hφK, hφs, ?_⟩
  · have hraw : ContDiffOn ℝ ∞
        (fun q : P × E => u (q.1, (extChartAt I a).symm q.2))
        (univ ×ˢ (extChartAt I a).target) :=
      scalarOnE_contDiffOn_prod (I := I) (f := fun t x => u (t, x)) a hu.contMDiffOn
    have hlocal : ContDiffOn ℝ ∞ φ (univ ×ˢ (extChartAt I a).target) :=
      hraw.congr (fun q hq => indicator_of_mem hq _)
    exact hlocal.contDiff_of_tsupport_subset
      (isOpen_univ.prod (isOpen_extChartAt_target a))
      (fun q hq => ⟨mem_univ _, (hφs hq).2⟩)
  · intro t y hy
    exact indicator_of_mem (show (t, y) ∈ univ ×ˢ (extChartAt I a).target from
      ⟨mem_univ _, hy⟩) _

end RicciFlow.Geometry.Coordinates
