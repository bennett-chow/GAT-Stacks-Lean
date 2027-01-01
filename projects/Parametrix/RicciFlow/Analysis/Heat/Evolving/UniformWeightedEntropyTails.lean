/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelUniformEntropy
import RicciFlow.Analysis.Heat.Evolving.UniformTerminalWeights

/-! # Uniform absolute tails for signed terminal-weight families -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {Λ E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual entropy tails remain uniformly small after multiplying by
any member of a uniformly bounded signed measurable terminal-weight family.
The cutoff is chosen before the terminal parameters and weight index. -/
theorem UniformTerminalWeightFamily.uniform_weighted_entropy_tails
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    {C : Set (ℝ × M)} (hC : IsCompact C) (hCab : C ⊆ Ioc a b ×ˢ univ)
    {w : Λ → (ℝ × M) → ℝ → M → ℝ} {w₀ : Λ → (ℝ × M) → ℝ}
    (hw : UniformTerminalWeightFamily g a C w w₀) :
    ∀ ε > 0, ∃ A₀ > 0, ∀ A ≥ A₀,
      ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ i, ∀ q ∈ C,
        (∫ y in (riemannianClosedBallOf (g q.1) q.2 (A * Real.sqrt τ))ᶜ,
          |terminalPotential (Module.finrank ℝ E) K q.2 q.1 τ y *
            terminalDensity K q.2 q.1 τ y * w i q τ y| ∂sliceVolume g (q.1 - τ)) ≤ ε := by
  have hCa : ∀ q ∈ C, a < q.1 := fun q hq => (hCab hq).1.1
  obtain ⟨B, hB, hbound⟩ := hw.eventual_bound hC hCa
  intro ε hε
  have hB1 : 0 < B + 1 := by linarith
  obtain ⟨A₀, hA₀, δ, hδ, ht⟩ := hK.uniform_entropy_tails hg (ε / (B + 1))
    (div_pos hε hB1)
  refine ⟨A₀, hA₀, fun A hA => ?_⟩
  filter_upwards [eventually_admissible_compact_terminal_gaps hC hCa,
    (gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds, hbound,
    hw.eventually_integrable_entropy hC hCab hK] with τ hτ hτδ hbw hiw i q hq
  let μ := sliceVolume g (q.1 - τ)
  let F (y : M) := terminalPotential (Module.finrank ℝ E) K q.2 q.1 τ y *
    terminalDensity K q.2 q.1 τ y
  let S := (riemannianClosedBallOf (g q.1) q.2 (A * Real.sqrt τ))ᶜ
  let U := (riemannianBallOf (g q.1) q.2 (A * Real.sqrt τ))ᶜ
  have hent := ht q.1 (hCab hq).1 q.2 A hA τ
    ⟨(hτ q hq).1, le_min hτδ.le (hτ q hq).2⟩
  have hi : Integrable (fun y => |F y|) μ := hent.1.abs
  have hSU : S ⊆ U := by
    intro y hy hball
    apply hy
    change riemannianEDistOf (g q.1) q.2 y ≤ ENNReal.ofReal (A * Real.sqrt τ)
    exact hball.le
  calc
    (∫ y in S, |F y * w i q τ y| ∂μ) ≤ ∫ y in S, B * |F y| ∂μ := by
      apply setIntegral_mono (hiw i q hq).abs.integrableOn (hi.const_mul B).integrableOn
      intro y
      change |F y * w i q τ y| ≤ B * |F y|
      rw [abs_mul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hbw i q hq y) (abs_nonneg _)
    _ = B * ∫ y in S, |F y| ∂μ := integral_const_mul _ _
    _ ≤ B * ∫ y in U, |F y| ∂μ := mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hi.integrableOn (Eventually.of_forall (fun y => abs_nonneg (F y)))
        (Eventually.of_forall hSU)) hB
    _ ≤ B * (ε / (B + 1)) := mul_le_mul_of_nonneg_left hent.2 hB
    _ ≤ ε := by
      have h := mul_le_mul_of_nonneg_right (show B ≤ B + 1 by linarith)
        (div_nonneg hε.le hB1.le)
      exact h.trans (mul_div_cancel₀ ε hB1.ne').le

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
