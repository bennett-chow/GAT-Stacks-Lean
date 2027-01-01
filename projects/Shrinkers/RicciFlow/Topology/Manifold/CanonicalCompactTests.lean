/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Topology.Manifold.ExhaustingCompactTests

/-! # Smooth unit tests on every sigma-compact manifold -/
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.Topology.Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

/-- A sigma-compact manifold has increasing smooth compact unit tests converging
to one, with every compact set eventually contained in their plateau neighborhood. -/
theorem exists_smooth_compact_unit_tests :
    ∃ f : ℕ → M → ℝ,
      (∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f n) ∧ HasCompactSupport (f n) ∧
        ∀ x, f n x ∈ Icc 0 1) ∧
      (∀ x, Monotone (fun n => f n x)) ∧
      (∀ Q : Set M, IsCompact Q → ∃ k, ∀ n ≥ k, f n =ᶠ[𝓝ˢ Q] 1) ∧
      ∀ x, Tendsto (fun n => f n x) atTop (𝓝 1) := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let L : CompactExhaustion M := default
  obtain ⟨f, hf, hmono, hplateau, _, hlim⟩ :=
    exists_exhausting_monotone_smooth_compact_tests (I := I) L L.isCompact (by
      intro Q hQ
      obtain ⟨k, hk⟩ := L.exists_superset_of_isCompact hQ
      exact ⟨k, fun n hn => hk.trans (L.subset hn)⟩)
  exact ⟨f, fun n => ⟨(hf n).1, (hf n).2.1, (hf n).2.2.1⟩, hmono, hplateau, hlim⟩

end RicciFlow.Topology.Manifold
