/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineCompactHeatSeed
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # Global bounds for varying signed seeds supported on a common chart compact -/
noncomputable section
open Set Filter Function DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- The zero extensions of smoothly varying source seeds are smooth on every late closed row
and obey one bound on the whole source, provided their chart values converge locally uniformly
and vanish outside a common compact set. No derivative bound outside the chart is needed. -/
theorem closedLine_varying_extended_seeds_bounded
    {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N] [T2Space N]
    (e : ℕ → M → N) (he : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (e i))
    (hin : ∀ i, Injective (e i)) (a : ℕ → M → ℝ) (v : M → ℝ)
    (hreg : ∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (a i)) {K : Set M} (hK : IsCompact K)
    (hsupp : ∀ᶠ i in atTop, ∀ y ∉ K, a i y = 0) (hlim : TendstoLocallyUniformly a v atTop) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ ((e i).extend (a i) 0) ∧ ∀ y, |(e i).extend (a i) 0 y| ≤ C := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have hv := hlim.continuous (hreg.mono (fun _ h => h.continuous)).frequently
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn hv.continuousOn
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (tendstoLocallyUniformly_iff_forall_isCompact.mp hlim K hK) 1 zero_lt_one
  refine ⟨max (b + 1) 0, le_max_right _ _, ?_⟩
  filter_upwards [hreg, hsupp, hunif] with i hi hzero herr
  have hc : HasCompactSupport (a i) := HasCompactSupport.intro' hK hK.isClosed hzero
  refine ⟨closedLine_compact_chart_seed_smooth (e i) (he i) (hin i) hi hc, ?_⟩
  intro y
  by_cases hyr : y ∈ range (e i)
  · obtain ⟨z, rfl⟩ := hyr
    rw [(hin i).extend_apply]
    by_cases hz : z ∈ K
    · have h₁ := herr z hz
      rw [Real.dist_eq] at h₁
      have h₂ := abs_sub_abs_le_abs_sub (v z) (a i z)
      have h₃ := abs_sub_abs_le_abs_sub (a i z) (v z)
      rw [abs_sub_comm] at h₃
      have h₄ := hb z hz
      rw [Real.norm_eq_abs] at h₄
      exact (show |a i z| ≤ b + 1 by linarith).trans (le_max_left _ _)
    · rw [hzero z hz, abs_zero]
      exact le_max_right _ _
  · rw [extend_apply' _ _ _ hyr, Pi.zero_apply, abs_zero]
    exact le_max_right _ _

end RicciFlow.VolumeDichotomy
