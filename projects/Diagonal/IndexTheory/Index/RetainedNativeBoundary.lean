import IndexTheory.Index.RetainedMixedAtlas
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.RetainedNativeBoundary
open Set Topology
open scoped ContDiff Manifold
open FixedBoundaryModel RetainedHalfspaceModel PositiveHalfspaceChart
variable {X Q : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace Q]
  [ChartedSpace (Halfspace X) Q] [IsManifold (model X) ∞ Q]

/-- Native manifold interior agrees with strictly positive literal radius in
ANY of the proved atlas charts, throughout its entire actual source. -/
theorem interior_iff_positive (e : OpenPartialHomeomorph Q (Halfspace X))
    (he : e ∈ atlas (Halfspace X) Q) {q : Q} (hq : q ∈ e.source) :
    (model X).IsInteriorPoint q ↔ 0<(e q).val.2 := by
  rw [(model X).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) he hq]
  constructor
  · intro h
    have hm := OpenPartialHomeomorph.interior_extend_target_subset_interior_range e h
    rw [interior_model_range] at hm
    exact hm
  · intro h
    apply e.mem_interior_extend_target (e.map_source hq)
    rw [interior_model_range]
    exact h

/-- Native manifold boundary agrees with zero literal radius in ANY actual
atlas chart. This is independent of the chartAt choice and needs no orientation. -/
theorem boundary_iff_zero (e : OpenPartialHomeomorph Q (Halfspace X))
    (he : e ∈ atlas (Halfspace X) Q) {q : Q} (hq : q ∈ e.source) :
    (model X).IsBoundaryPoint q ↔ (e q).val.2=0 := by
  rw [(model X).isBoundaryPoint_iff_not_isInteriorPoint,interior_iff_positive e he hq,not_lt]
  exact ⟨fun h => le_antisymm h (e q).property,fun h => h.le⟩

/-- Every point in an actual converted interior chart is a native interior
point. The exponential model coordinate stays strictly positive globally. -/
theorem interior_of_interior_chart (e : OpenPartialHomeomorph Q (X × ℝ))
    (he : interiorChart e ∈ atlas (Halfspace X) Q) {q : Q} (hq : q ∈ e.source) :
    (model X).IsInteriorPoint q := by
  have hc : q ∈ (interiorChart e).source := by rwa [interiorChart_source]
  apply (interior_iff_positive (interiorChart e) he hc).mpr
  exact Real.exp_pos _

/-- An actual local dichotomy identifies the ENTIRE native manifold boundary
with the specified original locus. Its membership is supplied by geometry,
while native boundary identification is derived from the charts. -/
theorem boundary_eq_of_local_dichotomy (B : Set Q)
    (hlocal : ∀ q : Q,
      (q ∈ B ∧ ∃ e : OpenPartialHomeomorph Q (Halfspace X),
        e ∈ atlas (Halfspace X) Q ∧ q ∈ e.source ∧ (e q).val.2=0) ∨
      (q ∉ B ∧ ∃ e : OpenPartialHomeomorph Q (X × ℝ),
        interiorChart e ∈ atlas (Halfspace X) Q ∧ q ∈ e.source)) :
    (model X).boundary Q=B := by
  ext q
  change (model X).IsBoundaryPoint q ↔ q ∈ B
  rcases hlocal q with ⟨hq,e,he,hs,hzero⟩ | ⟨hq,e,he,hs⟩
  · exact iff_of_true ((boundary_iff_zero e he hs).mpr hzero) hq
  · have hi := interior_of_interior_chart e he hs
    exact iff_of_false (by rw [(model X).isBoundaryPoint_iff_not_isInteriorPoint]; exact not_not_intro hi) hq

end IndexTheory.Index.RetainedNativeBoundary
#lint- only unusedArguments simpNF synTaut
