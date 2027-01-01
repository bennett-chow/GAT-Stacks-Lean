import IndexTheory.Topology.PuncturedDomainAtlas
import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.ConnectedComponents

/-! # The literal boundary of a domain punctured by coordinate balls -/
noncomputable section
open Set Metric Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology

private theorem frontier_inter_eq_union {X : Type*} [TopologicalSpace X]
    {K L : Set X} (hK : IsClosed K) (hL : IsClosed L)
    (hKL : frontier K ⊆ L) (hLK : frontier L ⊆ K) :
    frontier (K ∩ L) = frontier K ∪ frontier L := by
  apply subset_antisymm
  · apply (frontier_inter_subset K L).trans
    intro x hx
    exact hx.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  · intro x hx
    rw [(hK.inter hL).frontier_eq,interior_inter]
    rcases hx with hx | hx
    · exact ⟨⟨hK.frontier_subset hx,hKL hx⟩,fun h => hx.2 h.1⟩
    · exact ⟨⟨hLK hx,hL.frontier_subset hx⟩,fun h => hx.2 h.2⟩

namespace BallChart
variable {n : ℕ} {A M : Type*} [Finite A] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M]

/-- The boundary of the complement of the actual finite ball union consists
exactly of the same coordinate spheres. -/
theorem frontier_ball_union_compl
    (c : A → BallChart (n+1) (𝓡 (n+1)) M)
    (hdisj : Pairwise fun a b => Disjoint
      ((c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 2)
      ((c b).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 2)) :
    frontier (⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1)ᶜ =
      ⋃ a, (c a).chart '' sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 := by
  obtain ⟨D,hD⟩ := exists_smoothBoundaryAtlas_ball_complement c hdisj
  have hclosed : IsClosed (⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1)ᶜ :=
    (isOpen_iUnion fun a => (c a).isOpen_chart_image_ball).isClosed_compl
  ext x
  constructor
  · intro hx
    let y : ↥(⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1)ᶜ :=
      ⟨x,hclosed.frontier_subset hx⟩
    exact (hD y).mp ((D.ambientChart_eq_zero_iff_mem_frontier y).mpr hx)
  · intro hx
    obtain ⟨a,z,hz,hzx⟩ := mem_iUnion.mp hx
    let zS : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 := ⟨z,hz⟩
    have hs := (c a).chart_sphere_mem_radialBoundaryChart_source zS
    have hzero := ((c a).radialBoundaryChart_zero_iff_mem_sphere zS hs).mpr ⟨z,hz,rfl⟩
    have hn := (not_mem_ball_union_iff_radialBoundaryChart_nonneg c hdisj a zS hs).mpr hzero.ge
    have hxL : x ∈ (⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1)ᶜ := hzx ▸ hn
    let y : ↥(⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1)ᶜ := ⟨x,hxL⟩
    exact (D.ambientChart_eq_zero_iff_mem_frontier y).mp ((hD y).mpr hx)

/-- The actual punctured subset has the original outer frontier and exactly
the finite family of removed coordinate spheres as its inner frontier. -/
theorem frontier_punctured_domain {K : Set M} (hK : IsClosed K)
    (c : A → BallChart (n+1) (𝓡 (n+1)) M)
    (hdisj : Pairwise fun a b => Disjoint
      ((c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 2)
      ((c b).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 2))
    (hinside : ∀ a, (c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1 ⊆ _root_.interior K) :
    frontier (K \ ⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1) =
      frontier K ∪ ⋃ a, (c a).chart '' sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 := by
  let U := ⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1
  have hclosed : IsClosed Uᶜ := (isOpen_iUnion fun a => (c a).isOpen_chart_image_ball).isClosed_compl
  have hU : U ⊆ _root_.interior K := iUnion_subset fun a =>
    (image_mono ball_subset_closedBall).trans (hinside a)
  have hKL : frontier K ⊆ Uᶜ := fun _ hx hu => hx.2 (hU hu)
  have hLK : frontier Uᶜ ⊆ K := by
    rw [frontier_ball_union_compl c hdisj]
    exact iUnion_subset fun a =>
      (image_mono sphere_subset_closedBall).trans ((hinside a).trans interior_subset)
  change frontier (K ∩ Uᶜ) = _
  rw [frontier_inter_eq_union hK hclosed hKL hLK,frontier_ball_union_compl c hdisj]

end BallChart
end DifferentialGeometry.Topology
