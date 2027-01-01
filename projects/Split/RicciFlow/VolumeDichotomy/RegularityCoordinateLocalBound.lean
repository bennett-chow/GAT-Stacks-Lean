/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ScalarRegularity
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # Local bounds from separate continuity of a heat coordinate -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {ε r : ℝ} {Y : ℝ → M → ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {μ : ℝ → Measure M}

/-- Every open spatial set contains an open anchor on which the original
coordinate stays bounded throughout the test interval. This uses precisely
the time differentiability and the smoothness of individual spatial slices. -/
theorem SingleHeatCoordinateTest.exists_local_uniform_bound
    (hY : SingleHeatCoordinateTest hn μ ε r Y)
    (D : Set M) (hD : IsOpen D) (hne : D.Nonempty) :
    ∃ V : Set M, V.Nonempty ∧ IsOpen V ∧ V ⊆ D ∧ ∃ B : ℝ,
      ∀ t ∈ Icc (-ε⁻¹*r^2) (-ε*r^2), ∀ x ∈ V, |Y t x| ≤ B := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) 𝓘(ℝ, E)
  let J := Icc (-ε⁻¹*r^2) (-ε*r^2)
  let F := fun n : ℕ => ⋂ t : J, {x : M | |Y t.val x| ≤ (n : ℝ)}
  have hF (n : ℕ) : IsClosed (F n) := isClosed_iInter fun t =>
    isClosed_le (hY.spatial_smooth t.val t.property).continuous.abs continuous_const
  have hcover : ⋃ n, F n = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    have hc : ContinuousOn (fun t => Y t x) J :=
      fun t ht => (hY.heat t ht x).continuousAt.continuousWithinAt
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    obtain ⟨n,hn'⟩ := exists_nat_ge B
    exact mem_iUnion.mpr ⟨n,mem_iInter.mpr (fun t =>
      (show |Y t.val x| ≤ B by simpa only [Real.norm_eq_abs] using hB t.val t.property).trans hn')⟩
  have hd := dense_iUnion_interior_of_closed hF hcover
  obtain ⟨x,hxF,hxD⟩ := hd.exists_mem_open hD hne
  obtain ⟨n,hn'⟩ := mem_iUnion.mp hxF
  refine ⟨D ∩ interior (F n),⟨x,hxD,hn'⟩,hD.inter isOpen_interior,inter_subset_left,
    n,?_⟩
  intro t ht y hy
  exact mem_iInter.mp (show y ∈ F n from interior_subset hy.2) ⟨t,ht⟩

end RicciFlow.VolumeDichotomy
