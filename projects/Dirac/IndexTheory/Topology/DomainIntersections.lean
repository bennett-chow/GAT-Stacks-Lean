import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph

/-! # Intersections of smooth domains with disjoint frontiers -/

open Set Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} [NeZero n] {K L : Set M}

/-- Intersecting two actual smooth domains with disjoint frontiers introduces
no corners. The atlas is obtained by restricting the original ambient charts. -/
def inter (C : SmoothBoundaryAtlas I n K) (D : SmoothBoundaryAtlas I n L)
    (hdisjoint : Disjoint (frontier K) (frontier L)) : SmoothBoundaryAtlas I n (K ∩ L) := by
  classical
  have hcover (x : ↥(K ∩ L)) : x.val ∈ interior K ∨ x.val ∈ interior L := by
    by_contra h
    have hnot := not_or.mp h
    exact Set.disjoint_left.mp hdisjoint
      ⟨subset_closure x.property.1, hnot.1⟩
      ⟨subset_closure x.property.2, hnot.2⟩
  have hcharts : ∀ x : ↥(K ∩ L), ∃ φ : PartialDiffeomorph I (𝓡 n) M
      (EuclideanSpace ℝ (Fin n)) ∞,
      x.val ∈ φ.source ∧ ∀ y ∈ φ.source, y ∈ K ∩ L ↔ 0 ≤ φ y 0 := by
    intro x
    rcases hcover x with hxK | hxL
    · let xL : L := ⟨x.val, x.property.2⟩
      let φ := DifferentialGeometry.Topology.PartialDiffeomorph.restrict
        (D.ambientChart xL) (interior K) isOpen_interior
      refine ⟨φ, ⟨D.mem_source xL, hxK⟩, ?_⟩
      intro y hy
      have hyK : y ∈ K := interior_subset hy.2
      change y ∈ K ∩ L ↔ 0 ≤ D.ambientChart xL y 0
      rw [mem_inter_iff, and_iff_right hyK]
      exact D.mem_iff xL y hy.1
    · let xK : K := ⟨x.val, x.property.1⟩
      let φ := DifferentialGeometry.Topology.PartialDiffeomorph.restrict
        (C.ambientChart xK) (interior L) isOpen_interior
      refine ⟨φ, ⟨C.mem_source xK, hxL⟩, ?_⟩
      intro y hy
      have hyL : y ∈ L := interior_subset hy.2
      change y ∈ K ∩ L ↔ 0 ≤ C.ambientChart xK y 0
      rw [mem_inter_iff, and_iff_left hyL]
      exact C.mem_iff xK y hy.1
  choose φ hφ hiff using hcharts
  exact ⟨φ, hφ, hiff⟩

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
