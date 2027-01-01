/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashBasepoint

/-! # Comparing actual kernel densities from potential differences -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- At ordered terminal times, an upper bound on the earlier potential
minus the later potential bounds the later density by the earlier density.
The time normalization has the favorable sign, including equal pole times. -/
theorem kernel_le_exp_mul_of_potential_sub_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s U V C : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsV : s < V)
    (hVU : V ≤ U) (hUb : U ≤ b) (p q x : M)
    (hf : kernelPotential g K s V q x - kernelPotential g K s U p x ≤ C) :
    K p U x s ≤ Real.exp C * K q V x s := by
  have hpi : 0 < 4 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hl := Real.log_le_log (mul_pos hpi (sub_pos.mpr hsV))
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hVU s) hpi.le)
  have hn : 0 ≤ (Module.finrank ℝ E : ℝ) / 2 := by positivity
  have hln := mul_le_mul_of_nonneg_left hl hn
  unfold kernelPotential at hf
  have hlog : Real.log (K p U x s) ≤ C + Real.log (K q V x s) := by
    linarith only [hf, hln]
  have he := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_add, Real.exp_log (hK.positive s U has (hsV.trans_le hVU) hUb p x),
    Real.exp_log (hK.positive s V has hsV (hVU.trans hUb) q x)] at he

/-- The same pointwise potential bound compares the actual measures
restricted to any measurable set where it holds. No global potential
bound, Ricci-flow equation or connectedness is assumed. -/
theorem conjugateKernelMeasure_restrict_le_of_potential_sub_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s U V C : ℝ} {A : Set M}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsV : s < V)
    (hVU : V ≤ U) (hUb : U ≤ b) (p q : M) (hA : MeasurableSet A)
    (hf : ∀ x ∈ A, kernelPotential g K s V q x - kernelPotential g K s U p x ≤ C) :
    (conjugateKernelMeasure g K U p s).restrict A ≤
      ENNReal.ofReal (Real.exp C) • (conjugateKernelMeasure g K V q s).restrict A := by
  rw [conjugateKernelMeasure_of_lt g K (hsV.trans_le hVU),
    conjugateKernelMeasure_of_lt g K hsV, restrict_withDensity hA,
    restrict_withDensity hA, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem hA] with x hx
  change ENNReal.ofReal (K p U x s) ≤ ENNReal.ofReal (Real.exp C) *
    ENNReal.ofReal (K q V x s)
  rw [← ENNReal.ofReal_mul (Real.exp_pos C).le]
  exact ENNReal.ofReal_le_ofReal
    (kernel_le_exp_mul_of_potential_sub_le hK has hsV hVU hUb p q x (hf x hx))

end RicciFlow.Bamler.Entropy
