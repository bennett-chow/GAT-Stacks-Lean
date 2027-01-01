import Continuation.SignatureSmoothMayerVietoris.Diffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! Open subsets of a chart on a boundaryless manifold are diffeomorphic to actual model opens. -/
noncomputable section
open Manifold TopologicalSpace Set Topology
open scoped Manifold ContDiff
namespace IndexTheory.DeRham
universe u
section Charts

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

private theorem chartTarget_open (x : M) : IsOpen (extChartAt I x).target := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  let e := extChartAt I x
  have hz : e.symm y ∈ (chartAt H x).source := by
    simpa only [e, extChartAt_source] using e.map_target hy
  have h := (I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero
    (chart_mem_atlas H x) hz).mp BoundarylessManifold.isInteriorPoint
  change e (e.symm y) ∈ interior e.target at h
  rw [e.right_inv hy] at h
  exact mem_interior_iff_mem_nhds.mp h

/-- The image of an open subset `U` of `M` under the extended chart at `x`, as an open subset
of `E` (for `U` inside the chart domain, this is `extChartAt I x '' U`). -/
def chartImage (x : M) (U : Opens M) : Opens E :=
  ⟨(extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (U : Set M),
    (continuousOn_extChartAt_symm (I := I) x).isOpen_inter_preimage
      (chartTarget_open I x) U.isOpen⟩

omit [BoundarylessManifold I M] [IsManifold I ∞ M] in
theorem mem_extChartAt_source_of_subset {x : M} {U : Opens M}
    (hU : (U : Set M) ⊆ (chartAt H x).source) (p : U) :
    (p : M) ∈ (extChartAt I x).source := by
  rw [extChartAt_source]
  exact hU p.2

/-- The extended chart restricted to an open subset of its domain, as an equivalence onto its
image. -/
def chartEquiv (x : M) (U : Opens M) (hU : (U : Set M) ⊆ (chartAt H x).source) :
    U ≃ chartImage I x U where
  toFun p := ⟨extChartAt I x p, (extChartAt I x).map_source
      (mem_extChartAt_source_of_subset I hU p), by
    change (extChartAt I x).symm (extChartAt I x p) ∈ U
    rw [(extChartAt I x).left_inv (mem_extChartAt_source_of_subset I hU p)]
    exact p.2⟩
  invFun q := ⟨(extChartAt I x).symm q, q.2.2⟩
  left_inv p := Subtype.ext ((extChartAt I x).left_inv (mem_extChartAt_source_of_subset I hU p))
  right_inv q := Subtype.ext ((extChartAt I x).right_inv q.2.1)

/-- **A chart restricted to an open subset of its domain is a diffeomorphism onto its image.** -/
def chartDiffeomorph (x : M) (U : Opens M) (hU : (U : Set M) ⊆ (chartAt H x).source) :
    U ≃ₘ⟮I, 𝓘(ℝ, E)⟯ chartImage I x U where
  toEquiv := chartEquiv I x U hU
  contMDiff_toFun := by
    refine (ContMDiff.subtypeVal_comp_iff (chartImage I x U) _).mp ?_
    intro p
    exact (contMDiffAt_subtype_iff (f := extChartAt I x)).mpr
      ((contMDiffOn_extChartAt (x := x)).contMDiffAt
        ((chartAt H x).open_source.mem_nhds (hU p.2)))
  contMDiff_invFun := by
    refine (ContMDiff.subtypeVal_comp_iff U _).mp ?_
    intro q
    exact (contMDiffAt_subtype_iff (f := (extChartAt I x).symm)).mpr
      ((contMDiffOn_extChartAt_symm x).contMDiffAt
        ((chartTarget_open I x).mem_nhds q.2.1))

end Charts
end IndexTheory.DeRham
