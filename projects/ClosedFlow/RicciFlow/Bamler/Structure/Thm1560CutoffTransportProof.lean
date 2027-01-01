/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560BackwardCutoffMassProof

/-! # Infrastructure for the worldline/Fubini step of Claim 15.65

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Claim 15.65
(`Cl_traj_dt_exist_unti_t_star`, l.5520–5566). This file does **not** prove
`Thm1560CutoffTransportStatement` (`Thm1560BackwardCutoffMassProof.lean`).

## Why the frozen target is not reached

The source writes `K(γ(𝔱(x) + τ); x) = (4πτ)^{-n/2} e^{-f(x)}` (l.5525–5528), with `γ` the
worldline of the base point: the base point **moves** with the time of `x`. The identity
`∂_𝔱 f = 0` (`eq_partial_tf_f_0`, from `eq_K_dt_invariant`) is invariance of
`K(z(𝔱(x) + τ); x)` along worldlines, and this is all `Thm1560KernelIdentity` gives
(`thm1560_kernel_survivalPoint_eq` shifts both arguments). The frozen support set
`thm1560CutoffSupport` uses `K(z; x)` with `z` **fixed**, which is not invariant along backward
worldlines (static `ℝⁿ`: `K(z; γ_y(t)) / K(z; y) = ((𝔱(z) - t₂) / (𝔱(z) - t))^{n/2}` at the
spatial centre, below `e^{-1}` once `t₂ - t` is large against `τ`). So the step
"`γ_y(t)` lies in the support set" has no proof from the hypotheses.

## What is proved here (reusable for a repaired statement)

* `measure_le_of_section_bound`: the Markov–Tonelli layer cake. If `G ⊆ X × ℝ` is measurable,
  `1 ≤ c · |G_y|` for `y ∈ A`, and the time sections of `G` have `ν`-mass at most `V t` on a
  set `T` containing the times of `G`, then `ν(A) ≤ c ∫_T V`.
* `isMaximalWorldlineOn_survivalPoint`: `t ↦ x(t)` on the survival times `I'_x` is a maximal
  worldline (the input of (b6)).
* `lt_of_mem_survivalTimes_of_not_mem`: a point not surviving back until `t₁ < 𝔱(x)` has all
  its survival times above `t₁`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

/-! ## The Markov–Tonelli layer cake -/

/-- **The Markov–Tonelli layer cake.** Let `G ⊆ X × ℝ` be measurable with all its times in `T`.
If every `y ∈ A` has `1 ≤ c · |{t : (y, t) ∈ G}|` and every time section `{y : (y, t) ∈ G}`,
`t ∈ T`, has `ν`-mass at most `V t`, then `ν(A) ≤ c ∫_T V`. No measurability of `A` is used. -/
theorem measure_le_of_section_bound {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν]
    {A : Set X} {G : Set (X × ℝ)} (hG : MeasurableSet G) {T : Set ℝ}
    (hGT : ∀ p ∈ G, p.2 ∈ T) (c : ℝ≥0∞)
    (hA : ∀ y ∈ A, 1 ≤ c * volume (Prod.mk y ⁻¹' G)) (V : ℝ → ℝ≥0∞)
    (hV : ∀ t ∈ T, ν ((fun y => (y, t)) ⁻¹' G) ≤ V t) :
    ν A ≤ c * ∫⁻ t in T, V t := by
  have hmeas : Measurable fun y => c * volume (Prod.mk y ⁻¹' G) :=
    (measurable_measure_prodMk_left hG).const_mul c
  have hsec : ∀ t, ν ((fun y => (y, t)) ⁻¹' G) ≤ T.indicator V t := by
    intro t
    by_cases ht : t ∈ T
    · rw [indicator_of_mem ht]
      exact hV t ht
    · have h0 : (fun y => (y, t)) ⁻¹' G = ∅ :=
        eq_empty_of_forall_notMem fun y hy => ht (hGT _ hy)
      rw [h0, measure_empty]
      exact zero_le
  calc ν A ≤ ν {y | 1 ≤ c * volume (Prod.mk y ⁻¹' G)} := measure_mono hA
    _ = 1 * ν {y | 1 ≤ c * volume (Prod.mk y ⁻¹' G)} := (one_mul _).symm
    _ ≤ ∫⁻ y, c * volume (Prod.mk y ⁻¹' G) ∂ν := mul_meas_ge_le_lintegral hmeas 1
    _ = c * ∫⁻ y, volume (Prod.mk y ⁻¹' G) ∂ν :=
        lintegral_const_mul c (measurable_measure_prodMk_left hG)
    _ = c * ∫⁻ t, ν ((fun y => (y, t)) ⁻¹' G) := by
        rw [← Measure.prod_apply hG, Measure.prod_apply_symm hG]
    _ ≤ c * ∫⁻ t, T.indicator V t := by gcongr with t; exact hsec t
    _ ≤ c * ∫⁻ t in T, V t := mul_le_mul_right (lintegral_indicator_le V T) c

/-! ## Maximal worldlines from survival -/

section Worldline

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
  {𝓢 : RicciFlow.Geometry.RicciFlowSpacetime I 𝓜}

/-- **The survival worldline is maximal**: `t ↦ x(t)` on `I'_x` is a maximal integral curve of
`∂_𝔱` (any extension `γ'` on `W' ⊇ I'_x` makes `x` survive until every time of `W'`). -/
theorem isMaximalWorldlineOn_survivalPoint (x : 𝓜) :
    IsMaximalWorldlineOn 𝓢 (𝓢.survivalPoint x) (𝓢.survivalTimes x) := by
  refine ⟨𝓢.ordConnected_survivalTimes x, ⟨_, 𝓢.time_mem_survivalTimes x⟩,
    𝓢.isWorldlineOn_survivalPoint_survivalTimes x, ?_⟩
  intro γ' W' hW' hWW' hγ' heq
  refine Subset.antisymm (fun t ht => ?_) hWW'
  have hx : 𝓢.time x ∈ W' := hWW' (𝓢.time_mem_survivalTimes x)
  refine ⟨γ' t, γ', hγ'.mono (hW'.uIcc_subset hx ht), ?_, rfl⟩
  rw [heq (𝓢.time_mem_survivalTimes x), 𝓢.survivalPoint_time x]

/-- **A backward non-survivor survives only after `t₁`**: if `t₁ < 𝔱(x)` and `x` does not
survive until `t₁`, every survival time of `x` exceeds `t₁`. -/
theorem lt_of_mem_survivalTimes_of_not_mem {x : 𝓜} {t₁ : ℝ} (ht₁ : t₁ < 𝓢.time x)
    (hns : t₁ ∉ 𝓢.survivalTimes x) {w : ℝ} (hw : w ∈ 𝓢.survivalTimes x) : t₁ < w := by
  by_contra hle
  exact hns ((𝓢.ordConnected_survivalTimes x).out hw (𝓢.time_mem_survivalTimes x)
    ⟨not_lt.1 hle, ht₁.le⟩)

end Worldline

end RicciFlow.Bamler.Structure
