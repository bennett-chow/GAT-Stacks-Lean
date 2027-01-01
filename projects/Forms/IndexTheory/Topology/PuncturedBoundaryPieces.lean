import IndexTheory.Topology.PuncturedDomainBoundary

/-! # Clopen pieces of the actual punctured frontier -/
noncomputable section
open Set Metric Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology

private theorem isClopen_of_finite_closed_partition
    {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (s : ι → Set X) (hs : ∀ i, IsClosed (s i))
    (hd : Pairwise fun i j => Disjoint (s i) (s j))
    (hc : ∀ x, ∃ i, x ∈ s i) (i : ι) : IsClopen (s i) := by
  have he : (s i)ᶜ = ⋃ j : {j : ι // j ≠ i}, s j.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := hc x
      have hji : j ≠ i := by intro h; subst j; exact hx hj
      exact mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩
    · intro hx hi
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact disjoint_left.mp (hd j.property) hj hi
  have hclosed : IsClosed (s i)ᶜ := by
    rw [he]
    exact isClosed_iUnion_of_finite fun j => hs j.val
  exact ⟨hs i,by simpa only [compl_compl] using hclosed.isOpen_compl⟩

namespace BallChart
variable {n : ℕ} {A M : Type*} [Finite A] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M]

omit [Finite A] [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M] in
/-- The outer frontier and the actual inner coordinate spheres are pairwise
 disjoint whenever the buffered balls are disjoint and lie inside the domain. -/
theorem pairwise_disjoint_punctured_frontier_pieces {K : Set M}
    (c : A → BallChart (n+1) (𝓡 (n+1)) M)
    (hdisj : Pairwise fun a b => Disjoint
      ((c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 2)
      ((c b).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 2))
    (hinside : ∀ a, (c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1
      ⊆ _root_.interior K) :
    Pairwise fun i j : Option A => Disjoint
      (i.elim (frontier K) (fun a =>
        (c a).chart '' sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1))
      (j.elim (frontier K) (fun a =>
        (c a).chart '' sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)) := by
  let s : Option A → Set M := fun j => j.elim (frontier K) (fun a =>
    (c a).chart '' sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)
  have houter (a : A) : Disjoint (frontier K) (s (some a)) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hx.2 (hinside a ((image_mono sphere_subset_closedBall) hy))
  have hd : Pairwise fun i j => Disjoint (s i) (s j) := by
    intro j k hjk
    cases j with
    | none =>
      cases k with
      | none => exact False.elim (hjk rfl)
      | some a => exact houter a
    | some a =>
      cases k with
      | none => exact (houter a).symm
      | some b =>
        apply (hdisj (fun h => hjk (congrArg some h))).mono
        · exact image_mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
        · exact image_mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  exact hd

/-- Each literal outer or inner sphere piece is open and closed in the actual
frontier of the punctured domain. `none` denotes the outer frontier; `some a`
denotes the sphere of the a-th removed coordinate ball. -/
theorem isClopen_punctured_frontier_piece {K : Set M} (hK : IsClosed K)
    (c : A → BallChart (n+1) (𝓡 (n+1)) M)
    (hdisj : Pairwise fun a b => Disjoint
      ((c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 2)
      ((c b).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 2))
    (hinside : ∀ a, (c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1
      ⊆ _root_.interior K) (i : Option A) :
    IsClopen {x : frontier (K \ ⋃ a, (c a).chart '' ball
        (0 : EuclideanSpace ℝ (Fin (n+1))) 1) |
      x.val ∈ i.elim (frontier K) (fun a =>
        (c a).chart '' sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)} := by
  let P := frontier (K \ ⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1)
  let s : Option A → Set M := fun j => j.elim (frontier K) (fun a =>
    (c a).chart '' sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)
  have hs : ∀ j, IsClosed (s j) := by
    intro j
    cases j with
    | none => exact isClosed_frontier
    | some a =>
      exact ((isCompact_sphere _ _).image_of_continuousOn
        ((c a).chart.contMDiffOn_toFun.continuousOn.mono (c a).sphere_subset_source)).isClosed
  have hd := pairwise_disjoint_punctured_frontier_pieces c hdisj hinside
  have hc : ∀ x : P, ∃ j, x.val ∈ s j := by
    intro x
    have hx := x.property
    dsimp only [P] at hx
    simp only [frontier_punctured_domain hK c hdisj hinside] at hx
    rcases hx with hx | hx
    · exact ⟨none,hx⟩
    · obtain ⟨a,ha⟩ := mem_iUnion.mp hx
      exact ⟨some a,ha⟩
  exact isClopen_of_finite_closed_partition (fun j => (Subtype.val : P → M) ⁻¹' s j)
    (fun j => (hs j).preimage continuous_subtype_val)
    (fun _ _ h => (hd h).preimage _) hc i

end BallChart
end DifferentialGeometry.Topology
