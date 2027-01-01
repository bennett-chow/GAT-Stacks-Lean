/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredRegularSpacetimeMaps

/-! # Exact coverage by the specified genuine regular charts -/
noncomputable section
open Set Filter Topology Manifold
open RicciFlow.Geometry
open scoped Manifold ContDiff NNReal
namespace Bamler.MetricFlow.CoveredRegularSpacetime
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I} {A : Set F.RegularChart} {n : ℕ}

/-- Every covered state is the literal image of a chart in the specified
family. This does not assert that the family covers all native regular states. -/
theorem exists_eq_toCoveredRegularSpacetime (z : CoveredRegularSpacetime F A n) :
    ∃ (φ : F.RegularChart) (hφ : φ ∈ A) (hn : φ.dim = n)
      (p : φ.toRegularPartChart.interiorTimeDomain × φ.Carrier),
      φ.toCoveredRegularSpacetime hφ hn p = z := by
  obtain ⟨_, ⟨φ, hφ, rfl⟩, hn, p, hp⟩ :=
    CoveredSpacetime.exists_eq_toCoveredSpacetime z
  exact ⟨φ, hφ, hn, p, hp⟩
end Bamler.MetricFlow.CoveredRegularSpacetime
