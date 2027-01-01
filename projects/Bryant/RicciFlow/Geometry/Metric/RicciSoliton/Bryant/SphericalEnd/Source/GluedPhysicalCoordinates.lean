/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SmoothPhysicalCoordinates

/-! # Smooth ambient coordinate extensions across a family of regular physical patches -/
noncomputable section
open Set Filter Topology DifferentialGeometry DifferentialGeometry.Geometry Manifold
open scoped ContDiff Manifold ENNReal NNReal Topology
namespace BryantBlueprint.SphericalEnd

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- True physical Euclidean coordinates defined in several lifted open charts
extend simultaneously near the marked core. Ambient cross-chart Lipschitz bounds
imply exact agreement of the prescriptions on every overlap. -/
theorem exists_smooth_coordinates_from_physical_patches {ι : Type*} {d : ℕ}
    (g : SmoothRiemannianMetric I M) {L : ℝ≥0} (hL : 0 < L) (O : ι → Set M)
    (ho : ∀ i, IsOpen (O i)) (f : ι → M → EuclideanSpace ℝ (Fin d))
    (hf : ∀ i, ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (f i) (O i))
    (hLip : ∀ i j, ∀ x ∈ O i, ∀ y ∈ O j, edist (f i x) (f j y) ≤ L * riemannianEDistOf g x y)
    {C : Set M} (hC : IsClosed C) (hcov : C ⊆ ⋃ i, O i) :
    ∃ Q : M → EuclideanSpace ℝ (Fin d), ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ Q ∧
      (∀ i, ∀ p ∈ C ∩ O i, Q =ᶠ[𝓝 p] f i) ∧
      ∀ p q, edist (Q p) (Q q) ≤ (((d : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal : ℝ≥0) : ℝ≥0∞) *
        (4 * (L : ℝ≥0∞)) * riemannianEDistOf g p q := by
  classical
  let F (x : M) := if h : ∃ i, x ∈ O i then f h.choose x else 0
  have heq {i : ι} {x : M} (hx : x ∈ O i) : F x = f i x := by
    have h : ∃ j, x ∈ O j := ⟨i,hx⟩
    rw [show F x = _ from dite_eq_left h]
    apply edist_eq_zero.mp
    apply le_antisymm _ zero_le
    simpa only [riemannianEDistOf_self,mul_zero] using hLip h.choose i x h.choose_spec x hx
  have hlocal {i : ι} {x : M} (hx : x ∈ O i) : F =ᶠ[𝓝 x] f i :=
    Filter.mem_of_superset ((ho i).mem_nhds hx) (fun _ h => heq h)
  have hr : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ F (⋃ i, O i) := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact (((hf i x hi).contMDiffAt ((ho i).mem_nhds hi)).congr_of_eventuallyEq
      (hlocal hi)).contMDiffWithinAt
  obtain ⟨Q,hQ,hcore,hQL⟩ := exists_smooth_euclidean_coordinate_extension g hL hC (isOpen_iUnion ho)
    hcov hr (by
      intro x hx y hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hy
      rw [heq hi,heq hj]
      exact hLip i j x hi y hj)
  refine ⟨Q,hQ,?_,hQL⟩
  intro i p hp
  have hQF : Q =ᶠ[𝓝 p] F := nhds_le_nhdsSet hp.1 hcore
  exact hQF.trans (hlocal hp.2)

end BryantBlueprint.SphericalEnd
