/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218SolitonAeEverywhereProof
import RicciFlow.Bamler.Structure.Box218ChartDefectUpgradeProof
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSetting
import RicciFlow.Bamler.MetricFlow.ParabolicLimitExtensionDensity

/-! # Box 2.18, child (P1-a1): the density of `μ_∞` is positive on `ℛ`, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18 (l.746–772), (2.19)
(l.748–752); Bamler II, arXiv:2008.09298v2, journal Theorem 9.12(d) for the density.

* `box218FlowDensity_eq_nonterminalDensity`: the limit times `(-T_∞, 0)` are right-open, so
  they are their own non-terminal times and `box218FlowDensity L` is the canonical density
  `nonterminalDensity` of `μ_∞` (`regularPartConjugateDensity_congr_times`).
* `box218FlowDensityPos : Box218FlowDensityPosStatement`, proved: `(-T_∞, 0)` is open, so every
  regular point has an earlier and a later time, and `nonterminalDensity_pos_of_mem_regularPart`
  (strong maximum principle for the conjugate heat equation on a chart, plus the full support of
  the pair) applies.
* Closers: `box218ShrinkerPotential_of_flowSolitonAe` (R2 over (P1-b) alone) and
  `box218ChartDefectUpgrade_of_localLowers` ((Ae-2) over (Ae-2a) + (Ae-2b)).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped ENNReal

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

namespace RicciFlow.Bamler.Structure

universe u

/-- `regularPartConjugateDensity` depends on its time set only through the set (a local copy of
`regularPartConjugateDensity_congr_times`, `LimitRowGlueFloorsDensity.lean`). -/
theorem box218_regularPartConjugateDensity_congr_times {I : Set ℝ} {F : MetricFlow.{u} I}
    (μ : F.ConjugateHeatFlow) {J₁ J₂ : Set ℝ} (h : J₁ = J₂) (hJI₁ : J₁ ⊆ I) (hJI₂ : J₂ ⊆ I)
    (hJc₁ : J₁.OrdConnected) (hJc₂ : J₂.OrdConnected) :
    regularPartConjugateDensity hJI₁ hJc₁ (ConjugateHeatFlow.restrict F μ hJI₁) =
      regularPartConjugateDensity hJI₂ hJc₂ (ConjugateHeatFlow.restrict F μ hJI₂) := by
  subst h
  rfl

/-- The limit times `(-T_∞, 0)` are their own non-terminal times. -/
theorem box218_nonterminalTimes_limit_eq {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) :
    nonterminalTimes L.limit.times = L.limit.times :=
  Subset.antisymm nonterminalTimes_subset fun t ht =>
    ⟨ht, box218_limitTimes_rightOpen L t ht⟩

/-- **`box218FlowDensity` is the canonical density** `nonterminalDensity` of `μ_∞`. -/
theorem box218FlowDensity_eq_nonterminalDensity {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ}
    {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) :
    box218FlowDensity L = nonterminalDensity L.ordConnected L.limit.conjugate :=
  box218_regularPartConjugateDensity_congr_times L.limit.conjugate
    (box218_nonterminalTimes_limit_eq L).symm _ _ _ _

/-- **(P1-a1) `Box218FlowDensityPosStatement`, proved.** See the module docstring. -/
theorem box218FlowDensityPos : Box218FlowDensityPosStatement := by
  intro n _ Y₀ τ₀ Tinf L z hz
  have ht : (z.time : ℝ) ∈ L.limit.times := z.time.2
  have hearlier : ∃ s ∈ L.limit.times, s < (z.time : ℝ) := by
    obtain ⟨s, hs, hlt⟩ := limitTimes_leftOpen Tinf _ (L.times_eq.le ht)
    exact ⟨s, L.times_eq.ge hs, hlt⟩
  rw [box218FlowDensity_eq_nonterminalDensity]
  exact nonterminalDensity_pos_of_mem_regularPart L.limit L.ordConnected hz hearlier
    (box218_limitTimes_rightOpen L _ ht)

/-- **(R2) `Box218ShrinkerPotentialStatement` over (P1-b) alone** (J460's
`box218ShrinkerPotential_of_posAe` with (P1-a1) proved). -/
theorem box218ShrinkerPotential_of_flowSolitonAe (hae : Box218FlowSolitonAeStatement) :
    Box218ShrinkerPotentialStatement :=
  box218ShrinkerPotential_of_posAe box218FlowDensityPos hae

/-- **(Ae-2) `Box218ChartDefectUpgradeStatement` over (Ae-2a) and (Ae-2b)** (J467's
`box218ChartDefectUpgrade_of_children` with (P1-a1) proved). -/
theorem box218ChartDefectUpgrade_of_localLowers (hD : Box218ChartDefectLocalLowerStatement)
    (hV : Box218ChartVolumeLocalLowerStatement) : Box218ChartDefectUpgradeStatement :=
  box218ChartDefectUpgrade_of_children box218FlowDensityPos hD hV

end RicciFlow.Bamler.Structure
