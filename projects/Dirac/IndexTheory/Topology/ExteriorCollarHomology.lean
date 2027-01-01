import IndexTheory.Topology.ExteriorCollarTruncation
import DifferentialGeometry.Topology.Homology.Manifold
import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas

/-! # Finite homology and Euler characteristic of collared exteriors -/
noncomputable section
open Set ContinuousMap DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory

variable {E H M L : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [TopologicalSpace L] {n : ℕ} [NeZero n] {K : Set M}

/-- An actual compact smooth core and its closed exterior collar supply finite
homology and the same independent homological Euler characteristic on the
ambient manifold and on every coordinate truncation. No curvature, metric,
orientation, or Euler-identity hypothesis is required. -/
theorem finiteHomologyType_and_eulerChar_exterior_collar
    (C : Topology.SmoothBoundaryAtlas I n K) (hK : IsCompact K)
    (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
    (hboundary : ∀ z : L, (e (z, ⟨0, by simp⟩) : M) ∈ K)
    (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
    (k : Type) [Field k] :
    Homology.finiteHomologyType k (TopCat.of M) ∧
      Homology.eulerChar k (TopCat.of M) = Homology.eulerChar k (TopCat.of K) ∧
      ∀ R : ℝ,
        Homology.finiteHomologyType k (TopCat.of (exteriorCollarTruncation e R)) ∧
        Homology.eulerChar k (TopCat.of (exteriorCollarTruncation e R)) =
          Homology.eulerChar k (TopCat.of M) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hfinite : Homology.finiteHomologyType k (TopCat.of K) :=
    Homology.finiteHomologyType_of_compact_manifold_withBoundary (n := n) k
  obtain ⟨F, _⟩ := exists_homotopyEquiv_of_exterior_collar hK.isClosed e hboundary hzero
  have hχ := Homology.eulerChar_eq_of_homotopyEquiv (X := TopCat.of M) (Y := TopCat.of K) k F
  refine ⟨(Homology.finiteHomologyType_iff_of_homotopyEquiv (X := TopCat.of M) (Y := TopCat.of K) k F).mpr hfinite, hχ, ?_⟩
  intro R
  obtain ⟨G, _⟩ := exists_homotopyEquiv_exteriorCollarTruncation
    hK.isClosed e hboundary hzero R
  exact ⟨(Homology.finiteHomologyType_iff_of_homotopyEquiv
      (X := TopCat.of (exteriorCollarTruncation e R)) (Y := TopCat.of K) k G).mpr hfinite,
    (Homology.eulerChar_eq_of_homotopyEquiv
      (X := TopCat.of (exteriorCollarTruncation e R)) (Y := TopCat.of K) k G).trans hχ.symm⟩

end IndexTheory
