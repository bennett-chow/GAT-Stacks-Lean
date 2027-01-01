/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Topology.Algebra.Support

/-!
# Intrinsic separation of scalar supports

A uniform native Riemannian distance lower bound on the raw support persists
on its closure. A positive bound against the complement of a set therefore
places the topological support inside that set. The scalar function need not
be continuous. The native local distance estimate suffices, so neither a
global metric construction nor a separation or boundary condition is needed.
-/

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A uniform intrinsic distance lower bound on raw support extends to
topological support, including infinite distances between components. -/
theorem le_riemannianEDistOf_of_mem_tsupport
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {D : Set M} {ε : ℝ≥0}
    (hsep : ∀ x ∈ Function.support u, ∀ y ∉ D,
      (ε : ℝ≥0∞) ≤ riemannianEDistOf g x y) :
    ∀ x ∈ tsupport u, ∀ y ∉ D, (ε : ℝ≥0∞) ≤ riemannianEDistOf g x y := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  intro x hx y hy
  by_contra h
  obtain ⟨r, hr, hrt⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp (lt_of_not_ge h)
  have hn : ∀ᶠ z in 𝓝 x, riemannianEDistOf g x z < (r : ℝ≥0∞) :=
    eventually_riemannianEDist_lt I x (ENNReal.coe_pos.mpr hr)
  change x ∈ closure (Function.support u) at hx
  obtain ⟨z, hzu, hxz⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually hn).exists
  have hz : riemannianEDistOf g z y ≤ (r : ℝ≥0∞) + riemannianEDistOf g x y := by
    apply (riemannianEDistOf_triangle g z x y).trans
    rw [riemannianEDistOf_comm g z x]
    exact add_le_add hxz.le le_rfl
  exact (not_lt_of_ge (hsep z hzu y hy)) (hz.trans_lt (by simpa [add_comm] using hrt))

/-- Positive intrinsic separation of raw support from the complement places
the entire topological support inside the set. -/
theorem tsupport_subset_of_riemannianEDistOf_separated
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {D : Set M} {ε : ℝ≥0}
    (hε : 0 < ε)
    (hsep : ∀ x ∈ Function.support u, ∀ y ∉ D,
      (ε : ℝ≥0∞) ≤ riemannianEDistOf g x y) :
    tsupport u ⊆ D := by
  intro x hx
  by_contra hxd
  have h := le_riemannianEDistOf_of_mem_tsupport g hsep x hx x hxd
  rw [riemannianEDistOf_self] at h
  exact (not_le_of_gt (ENNReal.coe_pos.mpr hε)) h

end DifferentialGeometry.Geometry.Riemannian
