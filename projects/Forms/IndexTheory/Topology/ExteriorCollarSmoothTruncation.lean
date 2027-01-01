import IndexTheory.Topology.ExteriorCollarFrontier
import DifferentialGeometry.Topology.Manifold.FiniteCollarBoundaryAtlas

/-! # Smooth coordinate truncations of an actual exterior collar -/
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

open private exists_boundaryChart_of_cylinder_side from
  DifferentialGeometry.Topology.Manifold.FiniteCollarBoundaryAtlas

namespace IndexTheory
variable {n : ℕ} {M L : Type*}
  [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin n)) L]
  [IsManifold (𝓡 n) ∞ L]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] {K : Set M}

/-- Smoothness of the actual open end supplies a smooth atlas on every positive
coordinate truncation. The closed collar controls the seam; the smooth map is
required to agree with that same collar on its entire positive-radius part. -/
theorem exists_smoothBoundaryAtlas_exteriorCollarTruncation
    (hK : IsClosed K) (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (p : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) (L × ℝ) M ∞)
    (hsource : univ ×ˢ Ioi (0 : ℝ) ⊆ p.source)
    (hp : ∀ (z : L) (r : ℝ) (hr : 0 < r),
      p (z, r) = (e (z, ⟨r, by exact hr.le⟩) : M))
    {R : ℝ} (hR : 0 < R) :
    ∃ C : SmoothBoundaryAtlas (𝓡 (n + 1)) (n + 1) (exteriorCollarTruncation e R),
      ∀ x : exteriorCollarTruncation e R,
        C.ambientChart x x.val 0 = 0 ↔
          x.val ∈ range (fun z : L => (e (z, ⟨R, by exact hR.le⟩) : M)) := by
  let shift := (Diffeomorph.refl (𝓡 n) L ∞).prodCongr (translateDiffeomorph R)
  let c := shift.toPartialDiffeomorph.trans p
  have hceq (z : L) : c (z, 0) = (e (z, ⟨R, by exact hR.le⟩) : M) := by
    change p (z, 0 + R) = _
    rw [zero_add]
    exact hp z R hR
  have hcsource : univ ×ˢ Ioo (-(R / 2)) (R / 2) ⊆ c.source := by
    rintro ⟨z,t⟩ ⟨_,ht⟩
    change True ∧ (z,t+R) ∈ p.source
    exact ⟨trivial,hsource ⟨mem_univ _,by change 0 < t+R; linarith [ht.1]⟩⟩
  have hcside (z : L) (t : ℝ) (ht : t ∈ Ioo (-(R/2)) (R/2)) :
      c (z,t) ∈ exteriorCollarTruncation e R ↔ 0 ≤ -t := by
    have htR : 0 < t+R := by linarith [ht.1]
    change p (z,t+R) ∈ exteriorCollarTruncation e R ↔ _
    rw [hp z (t+R) htR,exteriorCollarTruncation_eq_radius_sublevel e hzero hR.le]
    change exteriorCollarRadius e (e (z,⟨t+R,htR.le⟩)) ≤ R ↔ _
    rw [exteriorCollarRadius_apply e hzero]
    simp only
    constructor <;> intro h <;> linarith
  classical
  have hcharts : ∀ x : exteriorCollarTruncation e R,
      ∃ φ : PartialDiffeomorph (𝓡 (n+1)) (𝓡 (n+1))
        M (EuclideanSpace ℝ (Fin (n+1))) ∞,
        x.val ∈ φ.source ∧
        (∀ y ∈ φ.source, y ∈ exteriorCollarTruncation e R ↔ 0 ≤ φ y 0) ∧
        (φ x.val 0 = 0 ↔ x.val ∈ frontier (exteriorCollarTruncation e R)) := by
    intro x
    by_cases hx : x.val ∈ interior (exteriorCollarTruncation e R)
    · obtain ⟨φ,hxφ,hφK,hpos⟩ :=
        exists_positiveChart_of_mem_open (n := n+1) isOpen_interior hx
      refine ⟨φ,hxφ,fun y hy =>
        iff_of_true (interior_subset (hφK hy)) (hpos y hy).le,?_⟩
      exact iff_of_false (ne_of_gt (hpos x.val hxφ)) (fun hxf => hxf.2 hx)
    · have hxf : x.val ∈ frontier (exteriorCollarTruncation e R) :=
        ⟨subset_closure x.property,hx⟩
      obtain ⟨z,hz⟩ := (frontier_exteriorCollarTruncation hK e hzero hR ▸ hxf)
      have hczx : c (z,0) = x.val := (hceq z).trans hz
      obtain ⟨φ,hxφ,hφ,hzeroφ⟩ := exists_boundaryChart_of_cylinder_side c
        (half_pos hR) hcsource false (by simpa only [Bool.false_eq_true, ↓reduceIte] using hcside) z
      refine ⟨φ,hczx ▸ hxφ,hφ,iff_of_true ?_ hxf⟩
      exact hczx ▸ hzeroφ
  choose φ hmem hiff hz using hcharts
  refine ⟨⟨φ,hmem,hiff⟩,fun x => ?_⟩
  rw [hz x,frontier_exteriorCollarTruncation hK e hzero hR]

end IndexTheory
