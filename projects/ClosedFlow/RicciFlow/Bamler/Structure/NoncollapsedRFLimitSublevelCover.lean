/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSubseqStarCoverUnif
import RicciFlow.Bamler.MetricFlow.SublevelCoverCore

/-! # The §2.3 sublevel cover, over the pole-centred Proposition 15.26

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_prelim_quanti_strat_XX`
(l.4909–4925) and `Prop_cover_sublevel_tdrrm` (l.4931–4945), in the Subsection 2.3 setting
(`Thm_more_general_F_limit`, l.666–671).

`NoncollapsedRFLimitSublevelCoverStatement` is closed over one child,
`NoncollapsedRFLimitPoleSublevelCoverStatement`: Proposition 15.26 at an interior pole
`x₀ ∈ 𝒳_{<0}`. The glue is the generic `Bamler.MetricFlow.sublevelSliceCover_of_poleCover`
(`SublevelCoverCore.lean`): at a time `t ∈ (-T_∞, 0)` choose, by openness of `(-T_∞, 0)`,
times `t - δ/2 < t < t + δ/2` of the flow and a pole `x₀` in the (nonempty, it carries the
probability `μ_{∞, t + δ/2}`) slice at `t + δ/2`.

The open interval `(-T_∞, 0)` has no greatest time and no final point in `L.flow`; this is why
the pole is interior. Bamler's final point `x_∞` (`ν_{x_∞;t} = μ_{∞,t}`) is not needed.

Box #6, `bamStruct_thm_2_5*`, `Cor_RRstar_RR`, `Box210NullEveryStatement` and `ℛ = ℛ*` are not
used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **Child: Proposition 15.26 at an interior pole, in the Subsection 2.3 setting**
(`Prop_prelim_quanti_strat_XX`, l.4909–4925; `Prop_cover_sublevel_tdrrm`, l.4931–4945;
`Thm_more_general_F_limit`, l.666): under Assumption 15.6 at `Δ ∈ [3, n + 2]`
(`k = n + 2 - Δ ∈ {0, …, n - 1}`), for every subsequence `κ`, every `r̃` along it, and every
pole `x₀ ∈ 𝒳_{<0}`, the sublevels `{t < t(x₀), r̃ ≤ r} ∩ P*(x₀; A, T⁻, 0)` have covers by
`≤ C r^{-n-2+Δ-ε}` cells `P*(q; r)` centred in the set, for `-T⁻ ∈ I` with margin
`t(x₀) - T⁻ - ε² ∈ I` (the source's `-T - ε² ∈ I`).

*Why true.* Restrict the rows to `(-T_i, t(x₀)]` and the limit to `(-T_∞, t(x₀)]`; pick row
points `x_i → x₀` within `𝔉 ∘ κ`
(`ConvergesWithinOnCompacts.exists_pointConvergesWithin_of_full_times`); (2.13) and
`Prop_NN_variation_bound` give `𝒩_{x_i}(τ) ≥ -Y'`. This is the Section 15 setting with greatest
time `t(x₀)` and poles `x_i`, i.e. the hypotheses of the proved original-sequence lemma
`CanonicalSplittingRegularity.exists_continuous_eventual_originalRadius_sublevel_cover`
(`T = t(x₀)`, `Iinf = (-T_∞, t(x₀)]`, `pinf = x₀`), whose conclusion is this cover. Its
remaining inputs are the transports (time restriction of the rows' metric flows to the windows,
`𝔉 ∘ κ` to the window correspondence, and the radius hypothesis from
`IsSubseqCurvatureRadius`) and the full support of `ν_{x₀;s}` on every slice. Alternatively,
it is Bamler's statement at the final point `x_∞`, since by the triangle inequality
`P*(x₀; A, T⁻, 0) ⊆ P*(x_∞; A + W₁(ν_{x₀;s}, μ_{∞,s}), -s)`, `s = t(x₀) - T⁻`. -/
def NoncollapsedRFLimitPoleSublevelCoverStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (Δ : ℕ), CanonicalSplittingRegularity.{0} n Δ → 3 ≤ Δ → Δ ≤ n + 2 →
    ∀ (κ : ℕ → ℕ), StrictMono κ → ∀ rad : L.flow.SpaceTime → ℝ≥0∞,
      IsSubseqCurvatureRadius L κ rad →
      ∀ x₀ : L.flow.SpaceTime, L.flow.PoleSublevelCover rad n Δ x₀

/-- **`NoncollapsedRFLimitSublevelCoverStatement` over the interior-pole child.** At
`t ∈ (-T_∞, 0)`, openness gives `δ > 0` with `t ± δ/2` in the times; the pole is any point of
the slice at `t + δ/2`, and `sublevelSliceCover_of_poleCover` exhausts the slice at `t`. -/
theorem noncollapsedRFLimitSublevelCover_of_pole
    (h : NoncollapsedRFLimitPoleSublevelCoverStatement) :
    NoncollapsedRFLimitSublevelCoverStatement := by
  intro n _ Y₀ τ₀ Tinf L Δ hΔ h3 hn κ hκ rad hrad t
  have ho : IsOpen L.limit.times := by
    rw [L.times_eq]
    exact (isOpen_lt continuous_id continuous_const).inter
      (isOpen_lt (ENNReal.continuous_ofReal.comp continuous_neg) continuous_const)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ho t t.2
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hb : (t : ℝ) + δ / 2 ∈ L.limit.times := hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ2]
    linarith)
  have ha : (t : ℝ) - δ / 2 ∈ L.limit.times := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ2]
    linarith)
  have hne : Nonempty (L.flow.Slice ⟨(t : ℝ) + δ / 2, hb⟩) :=
    nonempty_of_isProbabilityMeasure
      ((L.limit.conjugate.probability ⟨(t : ℝ) + δ / 2, hb⟩ : Measure _))
  let x₀ : L.flow.SpaceTime := ⟨⟨(t : ℝ) + δ / 2, hb⟩, Classical.choice hne⟩
  exact sublevelSliceCover_of_poleCover L.flow L.ordConnected L.hConcentrated rad n Δ t x₀
    (by change (t : ℝ) < t + δ / 2; linarith) ⟨_, ha, by linarith⟩
    (h L Δ hΔ h3 hn κ hκ rad hrad x₀)

end RicciFlow.Bamler.Structure
