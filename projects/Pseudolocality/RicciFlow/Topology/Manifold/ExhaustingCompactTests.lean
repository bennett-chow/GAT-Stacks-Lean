/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Manifold.MonotoneCompactTests

/-! # The same compact tests exhaust every compact set by neighborhoods -/

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.Topology.Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

/-- Preserve the prescribed exhausting cores and obtain one increasing sequence
of smooth compact tests eventually equal to one on a neighborhood of each compact
set. Pointwise convergence is obtained from eventual equality, with no derivative
bound assumed or asserted uniformly in the test index. -/
theorem exists_exhausting_monotone_smooth_compact_tests
    (K : ℕ → Set M) (hK : ∀ n, IsCompact (K n))
    (hcover : ∀ L : Set M, IsCompact L → ∃ k, ∀ n ≥ k, L ⊆ K n) :
    ∃ h : ℕ → M → ℝ,
      (∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (h n) ∧ HasCompactSupport (h n) ∧
        (∀ x, h n x ∈ Icc 0 1) ∧ h n =ᶠ[𝓝ˢ (K n)] 1) ∧
      (∀ x, Monotone (fun n => h n x)) ∧
      (∀ L : Set M, IsCompact L → ∃ k, ∀ n ≥ k, h n =ᶠ[𝓝ˢ L] 1) ∧
      (∀ x, ∀ᶠ n in atTop, h n x = 1) ∧
      ∀ x, Tendsto (fun n => h n x) atTop (𝓝 1) := by
  obtain ⟨h, hdata, hmono⟩ := exists_monotone_smooth_compact_tests (I := I) K hK
  have hexhaust : ∀ L : Set M, IsCompact L → ∃ k, ∀ n ≥ k, h n =ᶠ[𝓝ˢ L] 1 := by
    intro L hL
    obtain ⟨k, hk⟩ := hcover L hL
    exact ⟨k, fun n hn => (hdata n).2.2.2.filter_mono (nhdsSet_mono (hk n hn))⟩
  have hevent (x : M) : ∀ᶠ n in atTop, h n x = 1 := by
    obtain ⟨k, hk⟩ := hexhaust {x} (isCompact_singleton (x := x))
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (hk n hn).self_of_nhdsSet (mem_singleton x)
  exact ⟨h, hdata, hmono, hexhaust, hevent,
    fun x => tendsto_const_nhds.congr' (Filter.EventuallyEq.symm (hevent x))⟩
end RicciFlow.Topology.Manifold
