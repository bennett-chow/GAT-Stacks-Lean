import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas
import DifferentialGeometry.Topology.Manifold.EuclideanBoundaryCoordinates

/-! # Smooth domain atlas on a closed interval times a boundaryless manifold -/

open Set Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace DifferentialGeometry.Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- The actual cylinder `M × [a,b]` has a smooth boundary atlas. At the lower
face the inward coordinate is `t-a`; at the upper face it is `b-t`. -/
def cylinderBoundaryAtlas {a b : ℝ} (hab : a < b) :
    SmoothBoundaryAtlas ((𝓡 n).prod 𝓘(ℝ, ℝ)) (n + 1)
      (Set.univ ×ˢ Set.Icc a b : Set (M × ℝ)) := by
  classical
  let K : Set (M × ℝ) := univ ×ˢ Icc a b
  have hcharts : ∀ x : K, ∃ φ : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ))
      (𝓡 (n + 1)) (M × ℝ) (EuclideanSpace ℝ (Fin (n + 1))) ∞,
      x.val ∈ φ.source ∧ ∀ y ∈ φ.source, y ∈ K ↔ 0 ≤ φ y 0 := by
    intro x
    let c := PartialDiffeomorph.extendedChart (I := 𝓡 n) x.val.1
    have hc : x.val.1 ∈ c.source := mem_extChartAt_source x.val.1
    by_cases ht : x.val.2 < b
    · let p := PartialDiffeomorph.prod c (translateDiffeomorph (-a)).toPartialDiffeomorph
      let q := PartialDiffeomorph.restrict p {y : M × ℝ | y.2 < b}
        (isOpen_lt continuous_snd continuous_const)
      let φ := q.trans (signedNormalFirstDiffeomorph n true).toPartialDiffeomorph
      refine ⟨φ, ⟨⟨⟨hc, mem_univ _⟩, ht⟩, mem_univ _⟩, ?_⟩
      intro y hy
      have hyb : y.2 < b := hy.1.2
      change (y.1 ∈ univ ∧ y.2 ∈ Icc a b) ↔ 0 ≤ y.2 + -a
      simp only [mem_univ, true_and, mem_Icc]
      constructor
      · intro h; linarith [h.1]
      · intro h; exact ⟨by linarith, hyb.le⟩
    · have hta : a < x.val.2 := lt_of_lt_of_le hab (le_of_not_gt ht)
      let p := PartialDiffeomorph.prod c (translateDiffeomorph (-b)).toPartialDiffeomorph
      let q := PartialDiffeomorph.restrict p {y : M × ℝ | a < y.2}
        (isOpen_lt continuous_const continuous_snd)
      let φ := q.trans (signedNormalFirstDiffeomorph n false).toPartialDiffeomorph
      refine ⟨φ, ⟨⟨⟨hc, mem_univ _⟩, hta⟩, mem_univ _⟩, ?_⟩
      intro y hy
      have hya : a < y.2 := hy.1.2
      change (y.1 ∈ univ ∧ y.2 ∈ Icc a b) ↔ 0 ≤ -(y.2 + -b)
      simp only [mem_univ, true_and, mem_Icc]
      constructor
      · intro h; linarith [h.2]
      · intro h; exact ⟨hya.le, by linarith⟩
  choose φ hmem hiff using hcharts
  exact ⟨φ, hmem, hiff⟩

end DifferentialGeometry.Topology
