/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityConsumerLemmas
import RicciFlow.Analysis.Heat.Evolving.KernelScalingGeometry

/-! # Diagonal boundary laws for the same explicitly rescaled kernel -/
set_option autoImplicit false
noncomputable section
open Set Filter
open RicciFlow.Analysis.Calculus
open scoped Topology
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality

/-- The diagonal potential limit is transported by any positive physical
rescaling and any time translation, for the same kernel expression. -/
theorem terminal_potential_tendsto_rescaled {M : Type*} (n : ℕ)
    (K : KernelFunction M) (p : M) {c : ℝ} (hc : 0 < c) (t₀ T : ℝ)
    (hzero : Tendsto (fun τ => terminalPotential n K p T τ p)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun τ => terminalPotential n (rescaledKernel n K c t₀) p
      (c * (T - t₀)) τ p) (𝓝[>] 0) (𝓝 0) := by
  have hdiv : Tendsto (fun τ : ℝ => τ / c) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [zero_div] using ht.div_const c
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact div_pos hτ hc
  apply (hzero.comp hdiv).congr'
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hp := terminalPotential_rescaledKernel n K hc (div_pos hτ hc) t₀ T p p
  simpa only [Function.comp_def, mul_div_cancel₀ _ hc.ne'] using hp.symm

/-- Both exact diagonal boundary limits survive rescaling on the exact
transformed time slab. No compactness or new kernel construction is required. -/
theorem DiagonalBoundaryLaw.parabolic_rescale
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
    {K : KernelFunction M} {a b : ℝ}
    (hdiag : DiagonalBoundaryLaw (E := E) K a b)
    (c : ℝ) (hc : 0 < c) (t₀ : ℝ) :
    DiagonalBoundaryLaw (E := E) (rescaledKernel (Module.finrank ℝ E) K c t₀)
      (c * (a - t₀)) (c * (b - t₀)) := by
  intro T hT p
  let e := parabolicTime c hc t₀
  have ht : e.symm T ∈ Ioc a b :=
    ⟨e.lt_symm_apply.mpr hT.1, e.symm_apply_le.mpr hT.2⟩
  have hz := (hdiag (e.symm T) ht p).1
  rw [nhdsWithin_Ioc_eq_nhdsGT (sub_pos.mpr ht.1)] at hz
  have hf := terminal_potential_tendsto_rescaled (Module.finrank ℝ E) K p hc t₀
    (e.symm T) hz
  have htime : c * (e.symm T - t₀) = T := e.apply_symm_apply T
  rw [htime] at hf
  rw [nhdsWithin_Ioc_eq_nhdsGT (sub_pos.mpr hT.1)]
  refine ⟨hf, ?_⟩
  have hs : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa only [mul_zero] using hs.mul hf

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
