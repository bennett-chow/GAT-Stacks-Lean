/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleOverPointLimit

/-! # The compactness child of clause (C) from varying-age subconvergence

`limitRowAlongCaptureSubconverge_of_subconverge'` proves the compactness child
`LimitRowAlongCaptureSubconvergeStatement E` (`LimitRowAlongCaptureRoute.lean`) from Lane C's
varying-age subconvergence `LimitRowRegularScaleSubconvergeStatement' E`
(`LimitRowRegularScaleStatements.lean`):

1. the density floor `K ≥ δ` at the relative times `τ ∈ [b₁, b₂]`, `b₂ < 0`, bounds the kernel
   potential: `f ≤ L := -log δ - (n/2) log(4π(-b₂))`;
2. `ρ := min r₀ (1 / max L 1)` gives the floors `RegularScaleFloor' (-τ) ρ`;
3. a subsequence has `τ → c ∈ [b₁, b₂]`, so the ages `-τ` tend to `-c > 0`;
4. the times of the within-`C` limit `p` are the limit of the times `τ`, so `t(p) = c`.

The `Setting` hypothesis and the window data `a`, `M` are not used.
`limitRowAlongCaptureSubconverge_of_pointLimit` composes this with Lane C's
`limitRowRegularScaleSubconverge'_of_pointLimit`.

This file is a leaf: nothing in Lane C's varying-age route imports it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The compactness child from varying-age subconvergence.** -/
theorem limitRowAlongCaptureSubconverge_of_subconverge'
    (h : LimitRowRegularScaleSubconvergeStatement'.{u} E) :
    LimitRowAlongCaptureSubconvergeStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS b₁ b₂ hab hb₁ hb₂ r₀ hr₀ δ hδ ξ₀ hξ₀ τ x hτ hrad hden
  -- Step 3: a subsequence `ξ₁` along which `τ → c ∈ [b₁, b₂]`.
  obtain ⟨c, hc, ξ₁, hξ₁, hτc⟩ := (isCompact_Icc (a := b₁) (b := b₂)).tendsto_subseq hτ
  -- Step 1: the density floor bounds the kernel potential by `L`.
  set L : ℝ := -Real.log δ - (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (-b₂))
    with hL
  -- Step 2: the scale `ρ`.
  set ρ : ℝ := min r₀ (1 / max L 1) with hρdef
  have hρ : 0 < ρ := lt_min hr₀ (one_div_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _)))
  have hLρ : L ≤ ρ⁻¹ := by
    have hm : 0 < max L 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hρle : ρ ≤ (max L 1)⁻¹ := by
      rw [hρdef]
      exact (min_le_right _ _).trans (one_div _).le
    exact (le_max_left _ _).trans ((le_inv_comm₀ hm hρ).2 hρle)
  have hfloor : ∀ k, (Z (φ (ξ₀ (ξ₁ k)))).RegularScaleFloor' (-τ (ξ₁ k)) ρ (x (ξ₁ k)) := by
    intro k
    refine ⟨?_, ?_⟩
    · rw [sub_neg_eq_add]
      exact le_trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)) (hrad (ξ₁ k))
    · refine le_trans ?_ hLρ
      unfold kernelPotential
      rw [sub_neg_eq_add]
      have h1 := Real.log_le_log hδ (hden (ξ₁ k))
      have hb : 0 < -b₂ := by linarith
      have hge : -b₂ ≤ (Z (φ (ξ₀ (ξ₁ k)))).T - ((Z (φ (ξ₀ (ξ₁ k)))).T + τ (ξ₁ k)) := by
        linarith [(hτ (ξ₁ k)).2]
      have h2 := Real.log_le_log (mul_pos (by positivity) hb)
        (mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ 4 * Real.pi))
      have hn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) / 2 := by positivity
      linarith [mul_le_mul_of_nonneg_left h2 hn]
  have hs : Tendsto (fun k => -τ (ξ₁ k)) atTop (𝓝 (-c)) := hτc.neg
  obtain ⟨κ', hκ', p, xs, hxs, hpc⟩ :=
    h Y Z hlim φ R C hZ (-c) (by linarith [hc.2]) ρ hρ (fun k => ξ₀ (ξ₁ k))
      (hξ₀.comp hξ₁) (fun k => -τ (ξ₁ k)) hs (fun k => x (ξ₁ k)) hfloor
  -- Step 4: the time of `p` is the limit `c` of the times.
  have hT := ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hpc).1
  have hT' : Tendsto (fun j => τ (ξ₁ (κ' j))) atTop (𝓝 (p.time : ℝ)) := by
    refine hT.congr fun n => ?_
    exact ((hxs n).1).trans (neg_neg _)
  have hpc' : (p.time : ℝ) = c :=
    tendsto_nhds_unique hT' (hτc.comp hκ'.tendsto_atTop)
  refine ⟨fun j => ξ₁ (κ' j), hξ₁.comp hκ', p, hpc' ▸ hc, hT', xs, fun n => ⟨?_, (hxs n).2⟩,
    hpc⟩
  exact ((hxs n).1).trans (neg_neg _)

/-- **The compactness child over Lane C's point-limit child.** -/
theorem limitRowAlongCaptureSubconverge_of_pointLimit
    (hpl : LimitRowRegularScalePointLimitStatement'.{u} E) :
    LimitRowAlongCaptureSubconvergeStatement.{u} E :=
  limitRowAlongCaptureSubconverge_of_subconverge'
    (limitRowRegularScaleSubconverge'_of_pointLimit hpl)

end RicciFlow.Bamler.Structure
