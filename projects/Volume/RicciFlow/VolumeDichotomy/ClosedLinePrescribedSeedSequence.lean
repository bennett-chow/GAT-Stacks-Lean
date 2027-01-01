/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineCompactHeatSeed

/-! # Smooth tests on the full source sequence from one prescribed chart tail

A comparison may supply smooth embeddings only after a strict extraction.
Use zero tests on omitted original rows. The exact compact test on every
retained row has the uniform gradient bound required for heat commutation.
-/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open scoped Topology Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N] [T2Space N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- One smooth test sequence on all original rows realizes the fixed chart
seed on exactly the given subsequence, with a uniform initial-energy bound
for every sequence of eventual probabilities. -/
theorem closedLine_exists_prescribed_compact_seed_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (e : ℕ → M → N)
    (he : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (e i)) (hin : ∀ i, Injective (e i))
    (hg : MetricCInfConvergenceOnCompacts (fun i => localPullMetric (G (σ i)) (e i) (he i)) g g)
    {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ) (hC : HasCompactSupport φ) :
    ∃ (ψ : ℕ → N → ℝ) (C : ℝ), (∀ n, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ (ψ n)) ∧
      (∀ i, ψ (σ i) = (e i).extend φ 0) ∧
      (∀ n ∉ range σ, ψ n = 0) ∧
      ∀ (ν : ℕ → Measure N), (∀ᶠ n in atTop, IsProbabilityMeasure (ν n)) →
        ∀ᶠ n in atTop, (∫ x, normGradSqFun (G n) (ψ n) x ∂ν n) ≤ C := by
  let f (i : ℕ) := (e i).extend φ 0
  let ψ := σ.extend f (fun _ => (0 : N → ℝ))
  have hret (i : ℕ) : ψ (σ i) = f i := hσ.injective.extend_apply _ _ _
  have hout {n : ℕ} (hn : n ∉ range σ) : ψ n = 0 := extend_apply' _ _ _ hn
  obtain ⟨C, hbound⟩ := closedLine_compact_chart_seed_initial_energy g (fun i => G (σ i))
    e he hin hg hφ hC
  refine ⟨ψ, max C 0, ?_, hret, fun _ hn => hout hn, ?_⟩
  · intro n
    by_cases hn : n ∈ range σ
    · obtain ⟨i, rfl⟩ := hn
      rw [hret]
      exact closedLine_compact_chart_seed_smooth _ (he i) (hin i) hφ hC
    · rw [hout hn]
      exact contMDiff_const
  · intro ν hν
    obtain ⟨a, ha⟩ := eventually_atTop.mp hbound
    filter_upwards [eventually_ge_atTop (σ a), hν] with n hn hprob
    by_cases hrow : n ∈ range σ
    · obtain ⟨i, rfl⟩ := hrow
      rw [hret]
      exact (ha i (hσ.le_iff_le.mp hn) (ν (σ i)) hprob).trans (le_max_left _ _)
    · rw [hout hrow]
      simpa only [normGradSqFun_def, Pi.zero_def, gradFun_const, map_zero, zero_apply,
        integral_zero] using (le_max_right C 0)

end RicciFlow.VolumeDichotomy
