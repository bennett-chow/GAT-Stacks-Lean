/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts

/-! # Local smooth extensions of the actual parabolically rescaled kernel -/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat.Evolving

open Pseudolocality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Joint kernel smoothness, including local extensions at the outer
time endpoints, is preserved by positive parabolic scaling. The density
exponent may be any natural number; no metric or kernel equation is used. -/
theorem KernelSmoothOn.rescaled {K : KernelFunction M} {a b c : ℝ}
    (hK : KernelSmoothOn (I := I) K a b) (hc : 0 < c) (n : ℕ) (t₀ : ℝ) :
    KernelSmoothOn (I := I) (rescaledKernel n K c t₀)
      (c * (a - t₀)) (c * (b - t₀)) := by
  let ψ : ℝ × M → ℝ × M := fun z => (t₀ + z.1 / c, z.2)
  let Φ : (ℝ × M) × (ℝ × M) → (ℝ × M) × (ℝ × M) :=
    fun z => (ψ z.1, ψ z.2)
  have hψ : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞ ψ := by
    have hh : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞
        (fun z : ℝ × M => (t₀ + z.1 * c⁻¹, z.2)) :=
      (contMDiff_const.add (contMDiff_fst.mul contMDiff_const)).prodMk contMDiff_snd
    simpa only [ψ, div_eq_mul_inv] using hh
  have hΦ : ContMDiff ((𝓘(ℝ).prod I).prod (𝓘(ℝ).prod I))
      ((𝓘(ℝ).prod I).prod (𝓘(ℝ).prod I)) ∞ Φ :=
    (hψ.comp contMDiff_fst).prodMk (hψ.comp contMDiff_snd)
  have htime (t : ℝ) : t₀ + c * (t - t₀) / c = t := by
    rw [mul_div_cancel_left₀ _ hc.ne']
    ring
  have hdomain : MapsTo Φ (kernelDomain M (c * (a - t₀)) (c * (b - t₀)))
      (kernelDomain M a b) := by
    intro z hz
    refine ⟨?_, ?_, ?_⟩
    · change a ≤ t₀ + z.2.1 / c
      rw [← htime a]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hz.1 hc.le)
    · change t₀ + z.2.1 / c < t₀ + z.1.1 / c
      exact add_lt_add_of_le_of_lt le_rfl (div_lt_div_of_pos_right hz.2.1 hc)
    · change t₀ + z.1.1 / c ≤ b
      rw [← htime b]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hz.2.2 hc.le)
  intro z hz
  obtain ⟨U, hU, F, hF, heq⟩ := hK (Φ z) (hdomain hz)
  refine ⟨Φ ⁻¹' U, hΦ.continuous.continuousAt.preimage_mem_nhds hU,
    fun w => c ^ (-(n : ℝ) / 2) * F (Φ w),
    contMDiffOn_const.mul (hF.comp hΦ.contMDiffOn (fun _ hw => hw)), ?_⟩
  intro w hw
  change c ^ (-(n : ℝ) / 2) * F (Φ w) =
    c ^ (-(n : ℝ) / 2) * kernelUncurry K (Φ w)
  exact congrArg (fun q => c ^ (-(n : ℝ) / 2) * q) (heq ⟨hw.1, hdomain hw.2⟩)

end RicciFlow.Analysis.Heat.Evolving
