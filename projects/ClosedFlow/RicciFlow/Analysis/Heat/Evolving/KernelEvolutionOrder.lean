/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure

/-! # Uniform ordered errors are preserved by the actual heat evolution -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A uniform nonnegative initial error stays in the same interval under
the supplied actual kernel, including the equal-time Dirac case. -/
theorem kernelEvolution_sub_mem_Icc_of_sub_mem_Icc
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s t ε : ℝ} (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    {φ ψ : M → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (herror : ∀ x, ψ x - φ x ∈ Icc (0 : ℝ) ε) (p : M) :
    kernelEvolution g K s ψ t p - kernelEvolution g K s φ t p ∈ Icc (0 : ℝ) ε := by
  let ν := conjugateKernelMeasure g K t p s
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has hst htb p
  have hiφ : Integrable φ ν := hφ.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hiψ : Integrable ψ ν := hψ.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hlo := integral_mono hiφ hiψ (fun x => sub_nonneg.mp (herror x).1)
  have hhi := integral_mono hiψ (hiφ.add (integrable_const (μ := ν) ε))
    (fun x => by
      change ψ x ≤ φ x + ε
      linarith only [(herror x).2])
  have hadd := integral_add hiφ (integrable_const (μ := ν) ε)
  change (∫ x, φ x + ε ∂ν) = (∫ x, φ x ∂ν) + (∫ _, ε ∂ν) at hadd
  simp only [integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, smul_eq_mul, one_mul] at hadd
  change (∫ x, ψ x ∂ν) ≤ ∫ x, φ x + ε ∂ν at hhi
  rw [hadd] at hhi
  rw [hK.kernelEvolution_eq_integral has hst htb p,
    hK.kernelEvolution_eq_integral has hst htb p]
  exact ⟨sub_nonneg.mpr hlo, sub_le_iff_le_add'.mpr hhi⟩
end RicciFlow.Analysis.Heat.Evolving
