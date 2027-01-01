/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923RStarStatement
import RicciFlow.Bamler.MetricFlow.Lemma923RStarMember
import RicciFlow.Bamler.MetricFlow.RegularChartOpenUnscathed
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSmoothAt

/-!
# Lemma 9.23, the `r_*(α)` clause, in the margin form

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Lemma 9.23 (`Lem_smooth_conv_local`, `synthflow31-arxiv-2.tex` l.5465–5476), the clause on
`r_*(α)`: the input of step B6 of the proof of Theorem 9.24 (l.6197–6290). The `r_*(α)` lane
(Air), checkpoint RS-F; the contract is `Lemma923RStarMargin` (`Lemma923RStarStatement`, lead
decision Q1/Q4, the related development).

## Main result

- `lemma923RStarMargin : Lemma923RStarMargin`. For every `H` and `α > 0` there is `r_* > 0` such
  that in every Section 9.4 setting with constant `H`, at every `x_∞` with a witness of
  Definition 9.20 of scale `r ∈ [α, α⁻¹]`, `H ≤ α⁻¹`, `liminf |B(x_i, r)| ≥ α`, `v^i(x_i) ≥ α`
  eventually, and times of `I^∞` at most `t(x_∞) - α` and at least `t(x_∞) + α`, the point
  `x_∞` is regular and, for every `T ∈ (0, r_*²]` with `t(x_∞) + T` at most a time of `I^∞`, the
  open parabolic neighbourhood `P°(x_∞; r_*, -r_*², T)` is unscathed in `R^∞` and lies in `R*`.

## The route

1. RS-A (`Lemma923RStarWitness`): the chart scale and volume constant of Definition 9.20 are
   fixed by `(H, α)`; RS-B (`Lemma923RStarDensity`, Lemma U): a density modulus fixed by the
   bounds; RS-C (`Lemma923RStarMass`): the stage mass, from the density bound `α`; RS-D0/RS-D1
   (`Lemma923ChartUniformMass`, `Lemma923RStarUniform`): UC3 and UC4 with constants fixed by
   `(H, α)` under the margins.
2. RS-D2 (`Lemma923RStarMember`, `exists_rStarMember`): along every subsequence an atlas member
   of Theorem 9.21 through `x_∞` with a compact chart ball of radius `2 r_*`, the window
   `(t(x_∞) - r_*², t(x_∞) + r_*²)` in its relatively interior times, and the stage bounds of
   Definition 9.20 at one scale `ρ` near its chart points; `r_*` and `ρ` depend on `(H, α)` only.
3. RS-F (here): `x_∞ ∈ R^∞` from the member along `σ = id`; `P°` unscathed in `R^∞` from its
   chart (`RegularChart.isOpenUnscathed_toRegularPartChart`); every point of `P°` is, along every
   subsequence, a chart point of the member (capture of the slice ball and uniqueness of
   survival), hence in `R*` (`isSmoothAt_of_forall_subseq_member`); it lies below a time of
   `I^∞` because `t(x_∞) + T` does.

## Route note

The proof of the margin form does not use Lemma 9.15(a): forward positivity comes from UC3 with
RS-C's stage mass inside RS-D1's window `δu(H, α)` (`Lemma923RStarUniform`). The statement change
itself is the margin form, adopted by the lead for B6 (`Lemma923RStarStatement`; without the
margins no window `δu(H, α)` exists, `Realization.UniformShape.forward_room`).

## Labels

`lemma923RStarMargin` is **C given the two margins**, on the statement-level grounds of S-924B's
frozen form (V-9: `P°` below a time of `I^∞` and in `R*`, `t_max` excluded; the density bound
eventually; `r_*` for each `(H, α)`). The margin form replaces the printed hypothesis
`t(x_∞) < sup I^∞` of the frozen text `Lemma923RStar`, whose status stays O. Proof dependencies
(`exists_rStarMember`) and the proof repair M9 (RS-C) are routes, not grounds. No K.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry

attribute [local instance] borelOf

/-- **Lemma 9.23, the `r_*(α)` clause, margin form** (the contract `Lemma923RStarMargin`). For
every `H` and `α > 0` there is `r_* > 0` such that, under the hypotheses of the clause and the two
time margins, `x_∞` is regular and `P°(x_∞; r_*, -r_*², T)` is unscathed in `R^∞` and lies in `R*`
for every admissible `T ≤ r_*²`. -/
theorem lemma923RStarMargin : Lemma923RStarMargin.{u, v} := by
  intro H α hα
  obtain ⟨rStar, ρ, hr, hρ, hprod⟩ := exists_rStarMember.{u, v} H hα
  refine ⟨rStar, hr, ?_⟩
  intro I P A C J hS hI hIn hcompat xInf wit h1 h2 h3 h4 h5 hm₀ hm₁
  have hmem := hprod P C J hS hI hIn hcompat xInf wit h1 h2 h3 h4 h5 hm₀ hm₁
  have hr2 : 0 < rStar ^ 2 := pow_pos hr 2
  -- `x_∞ ∈ R^∞`, along `σ = id`
  obtain ⟨ns₀, -, K₀, c₀, hT₀, hc₀, hK₀, hwin₀, -⟩ := hmem id strictMono_id
  let φ₀ : (P none).flow.RegularChart := K₀.lim
  have hreg : xInf ∈ (P none).flow.regularPart := by
    have hx := φ₀.isRegularPoint (c₀, ⟨_, hT₀.1⟩) hT₀.2
    rw [show φ₀.toSpaceTime (c₀, ⟨_, hT₀.1⟩) = xInf from hc₀] at hx
    exact hx
  refine ⟨hreg, fun T hT hTs => ⟨?_, ?_⟩⟩
  · -- `P°` unscathed in `R^∞`
    have hx : (⟨xInf, hreg⟩ : (P none).flow.regularPart) =
        φ₀.toRegularPartChart (c₀, ⟨_, hT₀⟩) := Subtype.ext hc₀.symm
    rw [hx]
    exact RegularChart.isOpenUnscathed_toRegularPartChart (hI none) (hIn none) (hcompat none) φ₀
      c₀ hT₀ hr hr2 hT.1
      hK₀ ((Ioo_subset_Ioo_right (by linarith [hT.2])).trans hwin₀)
  · -- `P° ⊆ R*`
    rintro _ ⟨z', hz', rfl⟩
    obtain ⟨hzP, hzt⟩ := hz'
    obtain ⟨y, hy, t', -, hsurv⟩ :=
      (regularSpacetime hI hIn hcompat none).mem_parabolicNbhd.1 hzP
    have htime : (regularSpacetime hI hIn hcompat none).time z' = t' := hsurv.time_eq
    have hzt' : t' ∈ Ioo ((xInf.time : ℝ) - rStar ^ 2) (xInf.time + T) := by
      rw [← htime]
      exact hzt
    obtain ⟨s, hs, hTs'⟩ := hTs
    refine isSmoothAt_of_forall_subseq_member hS hI hIn hcompat z'.1
      (fun hg => absurd (hg.2 hs) (not_le.2 (by
        have : ((z'.1.time : ℝ)) = t' := htime
        linarith [hzt'.2]))) wit.point hρ fun σ hσ => ?_
    obtain ⟨ns, hns, K, c, hT', hc, hK, hwin, hsb⟩ := hmem σ hσ
    let φ : (P none).flow.RegularChart := K.lim
    have hx : (⟨xInf, hreg⟩ : (P none).flow.regularPart) =
        φ.toRegularPartChart (c, ⟨_, hT'⟩) := Subtype.ext hc.symm
    have hcap := φ.sliceBall_subset_image_riemannianBallOf (hI none) (hIn none) (hcompat none) c
      hT' (by positivity : 0 < 2 * rStar) hK
    rw [mul_div_cancel_left₀ rStar two_ne_zero, ← hx] at hcap
    obtain ⟨q, hq, rfl⟩ := hcap hy
    have ht'w : t' ∈ Ioo ((xInf.time : ℝ) - rStar ^ 2) (xInf.time + rStar ^ 2) :=
      ⟨hzt'.1, by linarith [hzt'.2, hT.2]⟩
    have hto : t' ∈ φ.openTimes := hwin ht'w
    have hseg : uIcc (xInf.time : ℝ) t' ⊆ φ.openTimes :=
      ((ordConnected_Ioo (a := (xInf.time : ℝ) - rStar ^ 2)
        (b := (xInf.time : ℝ) + rStar ^ 2)).uIcc_subset
        ⟨by linarith, by linarith⟩ ht'w).trans hwin
    have hzeq := hsurv.unique (RicciFlowSpacetime.survivesTo_chart
      (𝓢 := (P none).flow.regularPartSpacetime (hI none) (hIn none) (hcompat none))
      ⟨φ, rfl⟩ q hT' hto hseg)
    refine ⟨ns, hns, K, q, ⟨t', hto.1⟩, ?_, hsb q hq t' ht'w⟩
    rw [hzeq]
    rfl

end Bamler.MetricFlow.SmoothConvergence

end
