/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.GaussianSourceResidual
import RicciFlow.Analysis.Integration.FiniteErrorEnergy

/-!
# Vanishing actual Gaussian profile residual on calibrated families

Three squared coordinate/score errors tending to zero produce the actual
spacetime residual and flux domains and vanishing residual L1 norm. Compact
translation sets have common coefficient bounds chosen before the sources.
-/

noncomputable section
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace AnalyticMMP.TerminalMetric
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
/-- Vanishing three-error calibration energy gives vanishing actual profile residual. -/
theorem tendsto_gaussian_profile_residual_zero
    {J : Type*} {l : Filter J}
    (g : J → SmoothRiemannianMetric I M) (m : J → M → ℝ)
    (v : J → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (X Y : J → C^∞⟮I, M; ℝ⟯)
    (μ : J → Measure M) [∀ i, IsProbabilityMeasure (μ i)]
    (τ : Measure ℝ) [IsFiniteMeasure τ]
    {K : Set ℝ} (hK : IsCompact K) (hτ : ∀ᵐ s ∂τ, s ∈ K)
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hca : HasCompactSupport a) (hcb : HasCompactSupport b)
    (he₁ : ∀ i, MemLp (fun x => mvfderiv I (X i) x (v i x) - 1) 2 (μ i))
    (he₂ : ∀ i, MemLp (fun x => mvfderiv I (Y i) x (v i x)) 2 (μ i))
    (he₃ : ∀ i, MemLp
      (fun x => weightedDivergence (g i) (m i) (v i) x + X i x / 2) 2 (μ i))
    (hE : Tendsto (fun i => (∫ x, (mvfderiv I (X i) x (v i x) - 1) ^ 2 ∂μ i) +
      (∫ x, (mvfderiv I (Y i) x (v i x)) ^ 2 ∂μ i) +
      (∫ x, (weightedDivergence (g i) (m i) (v i) x + X i x / 2) ^ 2 ∂μ i)) l (𝓝 0)) :
    let w := fun i s x => gaussianPlaneProfile a b s (X i x, Y i x)
    (∀ i, Integrable
      (fun p : ℝ × M => continuityResidual (g i) (m i) (v i) (w i) p.1 p.2)
      (τ.prod (μ i)) ∧
      Integrable (fun p : ℝ × M =>
        weightedDivergence (g i) (m i) (w i p.1 • (v i : (x : M) → TangentSpace I x)) p.2)
        (τ.prod (μ i))) ∧
    Tendsto (fun i => ∫ p : ℝ × M,
      |continuityResidual (g i) (m i) (v i) (w i) p.1 p.2| ∂τ.prod (μ i)) l (𝓝 0) := by
  let e : J → Fin 3 → M → ℝ := fun i => ![
    fun x => mvfderiv I (X i) x (v i x) - 1,
    fun x => mvfderiv I (Y i) x (v i x),
    fun x => weightedDivergence (g i) (m i) (v i) x + X i x / 2]
  have he (i : J) (j : Fin 3) (_ : j ∈ Finset.univ) : MemLp (e i j) 2 (μ i) := by
    fin_cases j
    · exact he₁ i
    · exact he₂ i
    · exact he₃ i
  have hsum := tendsto_sum_integral_abs_of_total_energy_tendsto_zero
    Finset.univ e he (by simpa [e, Fin.sum_univ_three] using hE)
  have hsum0 : Tendsto (fun i => (∫ x, |mvfderiv I (X i) x (v i x) - 1| ∂μ i) +
      (∫ x, |mvfderiv I (Y i) x (v i x)| ∂μ i) +
      (∫ x, |weightedDivergence (g i) (m i) (v i) x + X i x / 2| ∂μ i)) l (𝓝 0) := by
    simpa [e, Fin.sum_univ_three] using hsum
  obtain ⟨C, _, hC⟩ := exists_uniform_bound_gaussianPlaneProfile_firstDerivatives ha hb hca hcb hK
  have hi (i : J) := gaussianProfile_residual_budget
    (g i) (m i) (v i) (X i).contMDiff (Y i).contMDiff ha hb (μ i) τ hτ hC
    ((he₁ i).integrable (by norm_num)) ((he₂ i).integrable (by norm_num))
    ((he₃ i).integrable (by norm_num))
  refine ⟨fun i => ⟨(hi i).1, (hi i).2.2⟩, ?_⟩
  apply squeeze_zero (fun i => integral_nonneg fun p => abs_nonneg _)
    (fun i => (hi i).2.1)
  simpa only [mul_zero] using hsum0.const_mul (τ.real Set.univ * C)
end AnalyticMMP.TerminalMetric

