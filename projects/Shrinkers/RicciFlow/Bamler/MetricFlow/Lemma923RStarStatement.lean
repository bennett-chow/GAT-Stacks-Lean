/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.OpenParabolic
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDensity
import RicciFlow.Bamler.MetricFlow.Lemma923ChartUniformCentre

/-!
# The `r_*(α)` clause of Lemma 9.23: the frozen statement and its margin form

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
Lemma 9.23 (`Lem_smooth_conv_local`, `synthflow31-arxiv-2.tex` l.5465–5476), the clause on
`r_*(α)`. It is the input of step B6 of the proof of Theorem 9.24 (l.6197–6290). The `r_*(α)` lane
(Air), the contract of the lane (the related development).

- `Lemma923RStar` is the printed clause in the `∩ X^∞_{<t_max}` form, frozen as text by scout
  S-924B (its probe, l.410–426). Its status stays O.
- `Lemma923RStarMargin` is the form adopted for B6 (lead decision Q1/Q4, the related development review notes): the
  hypothesis `t(x_∞) < sup I^∞` is replaced by two time margins, a time of `I^∞` at most
  `t(x_∞) - α` and one at least `t(x_∞) + α`. Every other binder and the conclusion are the
  frozen ones. Its text is frozen at the project notes l.74–92 (`ae83eabc3`).
- `lemma923RStarMargin_of_lemma923RStar`: the frozen form implies the margin form.
- `Realization.UniformShape.forward_room`, `Realization.UniformShape.backward_room` (gap M7 of
  the lane's plan): a realization of uniform shape `(δu, ρu, A')` has `δu` of time room inside
  `I^∞` on both sides of `t(x_∞)`. So no `δu` depending only on `(H, α)` exists near the ends of
  `I^∞`, and the uniform chart realizations of Lemma 9.23 (UC4) cannot serve the frozen form near
  `inf I^∞` or `sup I^∞`; the margins remove exactly this.

## Labels

`Lemma923RStar` and `Lemma923RStarMargin` are definitions (D, contract texts).
`lemma923RStarMargin_of_lemma923RStar`, `Realization.UniformShape.forward_room` and
`Realization.UniformShape.backward_room` are **P**.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry

attribute [local instance] borelOf

/-- **The `r_*(α)` clause of Lemma 9.23, frozen text** (a `Prop`, not asserted here). For every
`H` and `α > 0` there is `r_* > 0` such that, in every Section 9.4 setting with constant `H`, at
every `x_∞ ∈ R*` with a Definition 9.20 witness of scale `r ∈ [α, α⁻¹]`, `H ≤ α⁻¹`,
`liminf |B(x_i, r)| ≥ α`, `v^i(x_i) ≥ α` eventually and `t(x_∞) < sup I^∞`, the open parabolic
neighbourhood `P°(x_∞; r_*, -r_*², T)` is unscathed in `R^∞` and lies in `R*`, for every
`T ≤ r_*²` with `t(x_∞) + T` at most a time of `I^∞` (this is the `∩ X^∞_{<t_max}` form). -/
def Lemma923RStar : Prop :=
  ∀ (H : ℝ≥0) (α : ℝ), 0 < α → ∃ rStar : ℝ, 0 < rStar ∧
    ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
      (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) (J : Set ℝ),
      Setting P C J H → ∀ (hI : ∀ o, (P o).times.OrdConnected)
      (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P)
      (xInf : (P none).flow.SpaceTime) (wit : Witness C J hI hIn hcompat xInf),
      α ≤ wit.scale → wit.scale ≤ α⁻¹ → (H : ℝ) ≤ α⁻¹ →
      ENNReal.ofReal α ≤
        liminf (fun n => regularBallVolume hI hIn hcompat (some n) (wit.point n) wit.scale) atTop →
      (∀ᶠ n in atTop, α ≤ nonterminalDensity (hI (some n)) (P (some n)).conjugate (wit.point n)) →
      (∃ s ∈ I none, (xInf.time : ℝ) < s) →
      ∃ h : xInf ∈ (P none).flow.regularPart, ∀ T ∈ Ioc 0 (rStar ^ 2),
        (∃ s ∈ I none, (xInf.time : ℝ) + T ≤ s) →
        (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨xInf, h⟩ rStar (rStar ^ 2) T ∧
        Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, h⟩ rStar
          (rStar ^ 2) T ⊆ smoothSet C J hI hIn hcompat

/-- **The margin form** (adopted for B6, the related development review notes). `Lemma923RStar` with its hypothesis
`t(x_∞) < sup I^∞` replaced by two time margins: `I^∞` contains a time `≤ t(x_∞) - α` and a time
`≥ t(x_∞) + α`. Every other binder and the conclusion are those of the frozen text. B6 applies it
on compact subsets of `P′_{<T*}`, where both margins are bounded below. -/
def Lemma923RStarMargin : Prop :=
  ∀ (H : ℝ≥0) (α : ℝ), 0 < α → ∃ rStar : ℝ, 0 < rStar ∧
    ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
      (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A) (J : Set ℝ),
      Setting P C J H → ∀ (hI : ∀ o, (P o).times.OrdConnected)
      (hIn : ∀ o, (P o).times.Nontrivial) (hcompat : RegularPartsCompatible P)
      (xInf : (P none).flow.SpaceTime) (wit : Witness C J hI hIn hcompat xInf),
      α ≤ wit.scale → wit.scale ≤ α⁻¹ → (H : ℝ) ≤ α⁻¹ →
      ENNReal.ofReal α ≤
        liminf (fun n => regularBallVolume hI hIn hcompat (some n) (wit.point n) wit.scale) atTop →
      (∀ᶠ n in atTop, α ≤ nonterminalDensity (hI (some n)) (P (some n)).conjugate (wit.point n)) →
      (∃ s ∈ I none, s ≤ (xInf.time : ℝ) - α) →
      (∃ s ∈ I none, (xInf.time : ℝ) + α ≤ s) →
      ∃ h : xInf ∈ (P none).flow.regularPart, ∀ T ∈ Ioc 0 (rStar ^ 2),
        (∃ s ∈ I none, (xInf.time : ℝ) + T ≤ s) →
        (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨xInf, h⟩ rStar (rStar ^ 2) T ∧
        Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, h⟩ rStar
          (rStar ^ 2) T ⊆ smoothSet C J hI hIn hcompat

/-- The frozen form implies the margin form (the forward margin gives `t(x_∞) < sup I^∞`). -/
theorem lemma923RStarMargin_of_lemma923RStar (h : Lemma923RStar.{u, v}) :
    Lemma923RStarMargin.{u, v} := by
  intro H α hα
  obtain ⟨rStar, hr, hrs⟩ := h H α hα
  refine ⟨rStar, hr, ?_⟩
  intro I P A C J hS hI hIn hcompat xInf wit h1 h2 h3 h4 h5 _ hm₁
  obtain ⟨s, hs, hts⟩ := hm₁
  exact hrs P C J hS hI hIn hcompat xInf wit h1 h2 h3 h4 h5 ⟨s, hs, by linarith⟩

section Obstruction

open Lemma923Map RicciFlow.Geometry.LocalFlowLimitAdapter

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

/-- **Forward room.** A realization of uniform shape `(δu, ρu, A')` has a time of `I^∞` beyond
`t(x_∞) + δu` (`below_top`, `le_hi`). So `δu < sup I^∞ - t(x_∞)`: no `δu ≥ δ₀(H, α)` near the
top. -/
theorem Lemma923Map.Realization.UniformShape.forward_room {D : Realization P C J H L τ xInf xs}
    {δu ρu A' : ℝ}
    (h : D.UniformShape δu ρu A') : ∃ s' ∈ I none, (xInf.time : ℝ) + δu < s' := by
  obtain ⟨s', hs', hhi⟩ := D.below_top
  exact ⟨s', hs', h.le_hi.trans_lt hhi⟩

/-- **Backward room.** A realization of uniform shape `(δu, ρu, A')` has
`(t(x_∞) - δu, t(x_∞)] ⊆ I^∞`: no `δu ≥ δ₀(H, α)` near `inf I^∞`. -/
theorem Lemma923Map.Realization.UniformShape.backward_room {D : Realization P C J H L τ xInf xs}
    {δu ρu A' : ℝ}
    (h : D.UniformShape δu ρu A') :
    Ioc ((xInf.time : ℝ) - δu) xInf.time ⊆ (P none).times := fun _ hq =>
  D.times_none ⟨h.lo_le.trans_lt hq.1, hq.2.trans_lt D.time_mem.2⟩

end Obstruction

end Bamler.MetricFlow.SmoothConvergence

end
