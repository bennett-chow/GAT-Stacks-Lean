/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedPerelman
import Mathlib.MeasureTheory.Integral.Average

/-!
# A kernel lower witness from the entropy average

For every actual positive-gap kernel column, its normalized potential is
at most its expectation somewhere. The expectation identity then gives
an explicit entropy-normalized lower kernel value at an actual earlier
pole. This is the step in Bamler I, arXiv:2008.07093v3, proof of
`Thm_upper_volume_bound`, lines 1798–1805 (`eq_lower_HK_bound`).

The same kernel, source volume and entropy reference are retained.
No Ricci equation, scalar bound, center, variance, energy estimate,
connectedness or positive-dimension premise is needed for this witness.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual kernel has an earlier pole with a lower value determined
by its pointed Nash entropy. Kernel probability and potential integrability
are produced internally. Both outer slab endpoints are allowed. -/
theorem exists_kernel_ge_pointedNashEntropy
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) :
    ∃ y : M, (4 * Real.pi * (t - s)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-pointedNashEntropy g K s t x - (Module.finrank ℝ E : ℝ) / 2) ≤
        K x t y s := by
  let ν := conjugateKernelMeasure g K t x s
  let f := kernelPotential g K s t x
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hf : Continuous f := (kernelPotential_contMDiff hK has hst htb x).continuous
  have hi : Integrable f ν :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨y, hy⟩ := exists_le_integral hi
  have hmean := pointedNashEntropy_eq_integral_potential hK has hst htb x
  change pointedNashEntropy g K s t x =
    (∫ w, f w ∂ν) - (Module.finrank ℝ E : ℝ) / 2 at hmean
  have hpot : f y ≤ pointedNashEntropy g K s t x + (Module.finrank ℝ E : ℝ) / 2 := by
    linarith only [hy, hmean]
  have hd := density_potential (Module.finrank ℝ E) (fun w => K x t w s)
    (sub_pos.mpr hst) (hK.positive s t has hst htb x)
  rw [perelmanPotential_eq_kernelPotential hK has hst htb x] at hd
  refine ⟨y, ?_⟩
  calc
    _ ≤ (4 * Real.pi * (t - s)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-f y) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (prefactor_pos (Module.finrank ℝ E) (sub_pos.mpr hst)).le
      linarith only [hpot]
    _ = K x t y s := congrFun hd y

end RicciFlow.Bamler.Entropy
