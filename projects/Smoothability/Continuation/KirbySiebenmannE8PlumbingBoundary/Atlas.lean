import Continuation.KirbySiebenmannE8PlumbingBoundary.Global
import Continuation.KirbySiebenmannE8PlumbingBoundary.Interior
import Mathlib.Geometry.Manifold.ChartedSpace

/-! The true compact E₈ plumbing as a topological four-manifold with its actual boundary atlas. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Smoothability.EightPlumbing

/-- Convert a homeomorphism of actual open neighborhoods to an ambient partial chart. -/
theorem plumbing_chart_of_opens {X H : Type} [TopologicalSpace X] [TopologicalSpace H]
    (U : Opens X) (V : Opens H) (e : U ≃ₜ V) (x : X) (hx : x ∈ U) :
    ∃ f : OpenPartialHomeomorph X H, f.source = U ∧ ∀ y : U, f y.val = (e y).val := by
  let : Nonempty U := ⟨⟨x, hx⟩⟩
  let t (u : U) := (e u).val
  have ht : IsOpenEmbedding t := V.isOpen.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  let : Nonempty H := ⟨t ⟨x, hx⟩⟩
  let a := ht.toOpenPartialHomeomorph t
  refine ⟨a.lift_openEmbedding U.isOpen.isOpenEmbedding_subtypeVal, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.lift_openEmbedding_source,
      show a.source = univ from ht.toOpenPartialHomeomorph_source t, image_univ, Subtype.range_coe]
  · intro y
    exact a.lift_openEmbedding_apply U.isOpen.isOpenEmbedding_subtypeVal

/-- Each preferred chart reads membership in the actual compact exposed faces as the vanishing
of its hyperplane coordinate on its whole source. -/
theorem exists_plumbing_boundary_chart (p : Plumbing) :
    ∃ f : OpenPartialHomeomorph Plumbing radialHalfSet, p ∈ f.source ∧
      ∀ y ∈ f.source, y ∈ exposedFaces ↔ (f y).val.2.2 = 0 := by
  have h : ∃ (U : Opens Plumbing) (V : Opens radialHalfSet), p ∈ U ∧
      ∃ e : U ≃ₜ V, ∀ y : U, y.val ∈ exposedFaces ↔ (e y).val.val.2.2 = 0 := by
    by_cases hp : p ∈ exposedFaces
    · exact exists_exposed_halfSpace_chart p hp
    · exact exists_unexposed_halfSpace_chart p hp
  obtain ⟨U, V, hp, e, he⟩ := h
  obtain ⟨f, hf, hy⟩ := plumbing_chart_of_opens U V e p hp
  refine ⟨f, hf.symm ▸ hp, ?_⟩
  intro y hfy
  have hyU : y ∈ (U : Set Plumbing) := hf ▸ hfy
  let z : U := ⟨y, hyU⟩
  exact (he z).trans (congrArg (fun q : radialHalfSet => q.val.2.2 = 0) (hy z)).to_iff.symm

/-- The actual original compact quotient equipped with a real four-half-space atlas. -/
@[instance_reducible] def plumbingChartedSpace : ChartedSpace radialHalfSet Plumbing where
  chartAt p := (exists_plumbing_boundary_chart p).choose
  mem_chart_source p := (exists_plumbing_boundary_chart p).choose_spec.1
  atlas := range fun p => (exists_plumbing_boundary_chart p).choose
  chart_mem_atlas p := ⟨p, rfl⟩

theorem plumbingChartedSpace_exposed_iff (p y : Plumbing)
    (hy : y ∈ (plumbingChartedSpace.chartAt p).source) :
    y ∈ exposedFaces ↔ ((plumbingChartedSpace.chartAt p) y).val.2.2 = 0 :=
  (exists_plumbing_boundary_chart p).choose_spec.2 y hy

end Smoothability.EightPlumbing
