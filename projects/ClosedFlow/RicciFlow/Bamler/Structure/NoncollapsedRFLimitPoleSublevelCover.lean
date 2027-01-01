/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitSublevelCover

/-! # The interior-pole sublevel cover over a pole with forward room

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Prop_prelim_quanti_strat_XX`
(l.4909–4925) and `Prop_cover_sublevel_tdrrm` (l.4931–4945), in the Subsection 2.3 setting
(`Thm_more_general_F_limit`, l.666–671).

`NoncollapsedRFLimitPoleSublevelCoverStatement` (the sublevel cover at an interior pole `x₀`)
is closed here over one child, `NoncollapsedRFLimitRoomPoleCoverStatement`: Proposition 15.26
at a pole `x₁` for the part of the sublevel lying at least `σ > 0` before `t(x₁)`, with the
centres in any prescribed subset of it.

## The glue (proved)

1. **Shifted pole.** Openness of `(-T_∞, 0)` gives `δ > 0` with `t₁ = t(x₀) + δ/2` a time of the
   flow; `x₁` is any point of the slice at `t₁` (nonempty: it carries `μ_{∞,t₁}`), and
   `σ = δ/2`, so `t(z) < t(x₀)` gives `t(z) + σ ≤ t₁`.
2. **Nesting.** `ν_{x₁;t(x₀)}` and `δ_{x₀}` are at finite `W₁`-distance `< A₂ ∈ ℕ`
   (`kernelProbability_wassersteinOnePrimal_ne_top`, `H_n`-concentration), so
   `x₀ ∈ P*(x₁; A₂, t₁ - t(x₀), 0)` and, by the triangle inequality
   (`parabolicNeighborhood_subset_of_mem_of_le`),
   `P*(x₀; A, T⁻, 0) ⊆ P*(x₁; A + A₂, T⁻ + t₁ - t(x₀), 0)`. Both have the base time
   `t(x₀) - T⁻`, so the margin `t(x₀) - T⁻ - ε² ∈ I` is the child's margin.
3. The child, applied to the subset `{t < t(x₀), r̃ ≤ r} ∩ P*(x₀; A, T⁻, 0)`, is the cover.

## Why the child is not discharged by `thm1528FullSublevelCoverPole`

* `LimitRow` needs tolerances `→ 0`, i.e. windows `[T - ε⁻¹, T]` of length `→ ∞`, and a limit
  over `Iic 0`; for finite `T_∞` this is not expressible (`NoncollapsedRFLimitRowBridge.lean`).
* `IsSubseqCurvatureRadius` is the limit of the two-sided radius on `(-T_i, 0)`. After
  truncation of the rows at `t₁`, only `min (r_trunc, √σ) = min (r_two, √σ)` holds below
  `t₁ - σ`; the truncated radii need not converge along `κ`, so `Thm1528IsFullRadius` (or the
  radius hypothesis of the original-sequence lemma) needs a re-selection (`Lem_tdrrm`(a) for the
  truncated rows) and the passage of `IsSubseqCurvatureRadius` to the subsequence.
* The covers of the proved results have centres in the `x₁`-sublevel and cells of the same
  radius `r`; moving the centres into the `x₀`-sublevel at the same radius needs the basic
  covering of Bamler I (`\HKBasicCovering`), which Bamler's proof of Prop 15.26 uses too. The
  child's hereditary clause (centres in any subset `S`) is exactly this.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

/-- **Child: Proposition 15.26 at a pole with forward room, with hereditary centres**
(`Prop_prelim_quanti_strat_XX`(b), l.4909–4925; `Prop_cover_sublevel_tdrrm`, l.4931–4945;
`Thm_more_general_F_limit`, l.666). In the Subsection 2.3 setting, under Assumption 15.6 at
`Δ ∈ [3, n + 2]`, along `κ` with the subsequence radius `r̃`: for every pole `x₁ ∈ 𝒳_{<0}`,
every `σ > 0`, every `A`, `T⁻` and `ε > 0` with the margin `t(x₁) - T⁻ - ε² ∈ I`, there are
`r₀ > 0`, `C₀ ≥ 0` such that for `r ∈ (0, r₀]` every subset `S` of
`{t + σ ≤ t(x₁), r̃ ≤ r} ∩ P*(x₁; A, T⁻, 0)` is covered by the cells `P*(q; r)` of at most
`C₀ r^{-n-2+Δ-ε}` centres `q ∈ S`.

*Why true.* Truncate the rows at `t₁ = t(x₁)` and pick row points `x_i → x₁` within `𝔉 ∘ κ`;
this is the Section 15 setting with final time `t₁` (pole bound from (2.13) and
`Prop_NN_variation_bound`). Pass (`Lem_tdrrm`(a)) to a subsequence along which the truncated
radii converge to `r̃_t`. As `r_two ≤ r_trunc` and `min (r_trunc, ρ) ≤ r_two` when every row time
within `ρ²` of the point is `≤ t₁`, at times `≤ t₁ - σ` and for `r < √σ` the sublevels
`{r̃ ≤ r}` and `{r̃_t ≤ r}` agree (`r₀ ≤ √σ`). Bamler's proof of Prop 15.26 covers
`{r̃_t ≤ r} ∩ P*(x₁; A, T⁻)` by `≤ C σ'^{-k-ε}` cells `P*(·; σ')`, `σ' = c⁻¹ r`, and the basic
covering of Bamler I splits each into boundedly many cells of radius `r / 2`; for each such
cell meeting `S` pick a point of `S` and enlarge the cell to radius `r` around it
(`parabolicNeighborhood_subset_reverse_of_le`). The base condition `t(q) - r² ∈ I` holds for
`r ≤ ε`, by the margin. -/
def NoncollapsedRFLimitRoomPoleCoverStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (Δ : ℕ), CanonicalSplittingRegularity.{0} n Δ → 3 ≤ Δ → Δ ≤ n + 2 →
    ∀ (κ : ℕ → ℕ), StrictMono κ → ∀ rad : L.flow.SpaceTime → ℝ≥0∞,
      IsSubseqCurvatureRadius L κ rad →
      ∀ (x₁ : L.flow.SpaceTime) (σ : ℝ), 0 < σ →
      ∀ (A Tm : ℝ≥0) (hbase : (x₁.time : ℝ) - Tm ∈ L.limit.times) (ε : ℝ), 0 < ε →
        (x₁.time : ℝ) - Tm - ε ^ 2 ∈ L.limit.times → ∃ r₀ C₀ : ℝ, 0 < r₀ ∧ 0 ≤ C₀ ∧
        ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) r₀ →
        ∀ S : Set L.flow.SpaceTime,
          S ⊆ {z | (z.time : ℝ) + σ ≤ x₁.time ∧ rad z ≤ (r : ℝ≥0∞)} ∩
            L.flow.parabolicNeighborhood x₁ A Tm 0 hbase →
          ∃ c : Finset L.flow.SpaceTime, (c : Set L.flow.SpaceTime) ⊆ S ∧
            (c.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - ε) ∧
            ∀ z ∈ S, ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ L.limit.times,
              z ∈ L.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

/-- **The interior-pole sublevel cover over the forward-room child.** Shift the pole forward by
`δ/2`, nest `P*(x₀; A, T⁻, 0)` in `P*(x₁; A + A₂, T⁻ + δ/2, 0)` (same base time), and apply
the child to the `x₀`-sublevel as the subset `S`. -/
theorem noncollapsedRFLimitPoleSublevelCover_of_roomPole
    (h : NoncollapsedRFLimitRoomPoleCoverStatement) :
    NoncollapsedRFLimitPoleSublevelCoverStatement := by
  intro n _ Y₀ τ₀ Tinf L Δ hΔ h3 hn κ hκ rad hrad x₀ A Tm hbase ε hε hmargin
  have ho : IsOpen L.limit.times := by
    rw [L.times_eq]
    exact (isOpen_lt continuous_id continuous_const).inter
      (isOpen_lt (ENNReal.continuous_ofReal.comp continuous_neg) continuous_const)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ho x₀.time x₀.time.2
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hb1 : (x₀.time : ℝ) + δ / 2 ∈ L.limit.times := hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ2]
    linarith)
  have hne : Nonempty (L.flow.Slice ⟨(x₀.time : ℝ) + δ / 2, hb1⟩) :=
    nonempty_of_isProbabilityMeasure
      ((L.limit.conjugate.probability ⟨(x₀.time : ℝ) + δ / 2, hb1⟩ : Measure _))
  let x₁ : L.flow.SpaceTime := ⟨⟨(x₀.time : ℝ) + δ / 2, hb1⟩, Classical.choice hne⟩
  have hx₁ : (x₁.time : ℝ) = x₀.time + δ / 2 := rfl
  let δN : ℝ≥0 := ⟨δ / 2, hδ2.le⟩
  have hδN : (δN : ℝ) = δ / 2 := rfl
  have he₂ : (x₁.time : ℝ) - δN = x₀.time := by rw [hx₁, hδN]; ring
  have hb₂ : (x₁.time : ℝ) - δN ∈ L.limit.times := by rw [he₂]; exact x₀.time.2
  let s : L.limit.times := ⟨(x₁.time : ℝ) - δN, hb₂⟩
  have hs1 : s ≤ x₁.time := by
    change (x₁.time : ℝ) - δN ≤ x₁.time
    linarith [δN.coe_nonneg]
  have hs0 : s ≤ x₀.time := by
    change (x₁.time : ℝ) - δN ≤ x₀.time
    rw [he₂]
  have hfin := L.flow.kernelProbability_wassersteinOnePrimal_ne_top L.hConcentrated
    s x₁.time x₀.time hs1 hs0 x₁.point x₀.point
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hfin
  have hmem : x₀ ∈ L.flow.parabolicNeighborhood x₁ (N : ℝ≥0) δN 0 hb₂ := by
    refine ⟨hs0, ?_, ?_⟩
    · rw [hx₁, NNReal.coe_zero]
      linarith
    · exact_mod_cast hN
  have heb : (x₁.time : ℝ) - ((Tm + δN : ℝ≥0) : ℝ) = (x₀.time : ℝ) - Tm := by
    rw [NNReal.coe_add, hx₁, hδN]
    ring
  have hbase' : (x₁.time : ℝ) - ((Tm + δN : ℝ≥0) : ℝ) ∈ L.limit.times := by
    rw [heb]
    exact hbase
  have hmargin' : (x₁.time : ℝ) - ((Tm + δN : ℝ≥0) : ℝ) - ε ^ 2 ∈ L.limit.times := by
    rw [heb]
    exact hmargin
  have hsub := L.flow.parabolicNeighborhood_subset_of_mem_of_le x₀ x₁ A (N : ℝ≥0) Tm δN 0 0
    (A + (N : ℝ≥0)) (Tm + δN) 0 le_rfl le_rfl (by simp) hbase hb₂ hbase' hmem
  obtain ⟨r₀, C₀, hr₀, hC₀, hc⟩ :=
    h L Δ hΔ h3 hn κ hκ rad hrad x₁ (δ / 2) hδ2 (A + (N : ℝ≥0)) (Tm + δN) hbase' ε hε
      hmargin'
  refine ⟨r₀, C₀, hr₀, hC₀, fun r hr => hc r hr _ ?_⟩
  rintro z ⟨⟨hzt, hzr⟩, hzP⟩
  refine ⟨⟨?_, hzr⟩, hsub hzP⟩
  rw [hx₁]
  linarith

/-- **`NoncollapsedRFLimitSublevelCoverStatement` over the forward-room child**, through
`noncollapsedRFLimitSublevelCover_of_pole`. -/
theorem noncollapsedRFLimitSublevelCover_of_roomPole
    (h : NoncollapsedRFLimitRoomPoleCoverStatement) :
    NoncollapsedRFLimitSublevelCoverStatement :=
  noncollapsedRFLimitSublevelCover_of_pole (noncollapsedRFLimitPoleSublevelCover_of_roomPole h)

end RicciFlow.Bamler.Structure
