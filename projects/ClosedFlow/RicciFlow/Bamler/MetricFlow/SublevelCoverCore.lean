/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.KernelTransportFinite
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhood

/-! # Slice exhaustion of pole-centred sublevel covers

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition 15.26
(`Prop_cover_sublevel_tdrrm`, l.4931–4945). The proposition covers the sublevel
`{r̃ ≤ r} ∩ P*(x; A, -T)` of a pole `x`; Theorem 15.28(a) and its consumers need the
slice-wise form: countably many pieces exhausting a slice `𝒳_t`, each lying above a time of the
flow, with covers of every exponent loss `η > 0`.

`sublevelSliceCover_of_poleCover` is that passage, generic over any `H`-concentrated metric
flow `F` over an interval `I`, a radius `rad`, a pole `x₀` after `t` and a time of `I` before
`t`. Its hypothesis is verbatim the conclusion shape of the original-sequence lemma
`CanonicalSplittingRegularity.exists_continuous_eventual_originalRadius_sublevel_cover` and of
`Thm1528FullSublevelCoverStatement` (centres in `{t < t(x₀), rad ≤ r} ∩ P*(x₀; A, T⁻, 0)`, the
margin `t(x₀) - T⁻ - ε² ∈ I`). The pieces are `{t < t(x₀)} ∩ P*(x₀; A, t(x₀) - s, 0)`,
`A ∈ ℕ`, `s = (a + t) / 2`: they exhaust `𝒳_t` because kernel transport distances are finite
in an `H`-concentrated flow (`kernelProbability_wassersteinOnePrimal_ne_top`). For `η > 0`
the pole cover is used at `ε = min η √(s - a)` (so the margin holds) and `r ≤ min r₀ 1`
(so `r^{e-ε} ≤ r^{e-η}`).
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal NNReal

universe u
namespace Bamler.MetricFlow

variable {I : Set ℝ}

/-- **The pole-centred sublevel cover of `Prop_cover_sublevel_tdrrm`** (l.4931–4935) at a pole
`x₀`: for every `A`, `T⁻` with `t(x₀) - T⁻ ∈ I` and every `ε > 0` with the margin
`t(x₀) - T⁻ - ε² ∈ I`, there are `r₀ > 0`, `C₀ ≥ 0` such that for `r ∈ (0, r₀]` the set
`{t < t(x₀), rad ≤ r} ∩ P*(x₀; A, T⁻, 0)` is covered by the cells `P*(q; r)` of at most
`C₀ r^{-n-2+Δ-ε}` centres `q` in that set. This is the conclusion shape of
`exists_continuous_eventual_originalRadius_sublevel_cover` and of
`Thm1528FullSublevelCoverStatement` at a fixed sequence. -/
def PoleSublevelCover (F : MetricFlow.{u} I) (rad : F.SpaceTime → ℝ≥0∞) (n Δ : ℕ)
    (x₀ : F.SpaceTime) : Prop :=
  ∀ (A Tm : ℝ≥0) (hbase : (x₀.time : ℝ) - Tm ∈ I) (ε : ℝ), 0 < ε →
    (x₀.time : ℝ) - Tm - ε ^ 2 ∈ I → ∃ r₀ C₀ : ℝ, 0 < r₀ ∧ 0 ≤ C₀ ∧
      ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) r₀ →
        ∃ c : Finset F.SpaceTime, (c : Set F.SpaceTime) ⊆
            {z | (z.time : ℝ) < x₀.time ∧ rad z ≤ (r : ℝ≥0∞)} ∩
              F.parabolicNeighborhood x₀ A Tm 0 hbase ∧
          (c.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - ε) ∧
          ∀ z ∈ {z : F.SpaceTime | (z.time : ℝ) < x₀.time ∧ rad z ≤ (r : ℝ≥0∞)} ∩
              F.parabolicNeighborhood x₀ A Tm 0 hbase,
            ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I,
              z ∈ F.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

/-- **Slice exhaustion of pole-centred sublevel covers** (the passage from
`Prop_cover_sublevel_tdrrm`, l.4931–4935, to the slice covers of Theorem 15.28(a)). The
conclusion is the body of `RicciFlow.Bamler.Structure.RadiusSublevelSliceCoverAt F rad n Δ t`.
-/
theorem sublevelSliceCover_of_poleCover (F : MetricFlow.{u} I) (hI : I.OrdConnected)
    {H : ℝ≥0} (hF : F.IsHConcentrated H) (rad : F.SpaceTime → ℝ≥0∞) (n Δ : ℕ) (t : I)
    (x₀ : F.SpaceTime) (htx : (t : ℝ) < x₀.time) (hleft : ∃ a ∈ I, a < t)
    (hcov : F.PoleSublevelCover rad n Δ x₀) :
    ∃ U : ℕ → Set F.SpaceTime,
      (∀ x : F.Slice t, ∃ A, (⟨t, x⟩ : F.SpaceTime) ∈ U A) ∧
      ∀ A, ∃ a σ : ℝ, a ∈ I ∧ 0 < σ ∧ (∀ z ∈ U A, a + σ ≤ (z.time : ℝ)) ∧
        ∀ η : ℝ, 0 < η → ∃ r₀ C₀ : ℝ, 0 < r₀ ∧ 0 ≤ C₀ ∧
          ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) r₀ →
            ∃ c : Finset F.SpaceTime, (c : Set F.SpaceTime) ⊆ {z | rad z ≤ r} ∩ U A ∧
              (c.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - η) ∧
              ∀ z ∈ U A, rad z ≤ r →
                ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I,
                  z ∈ F.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb := by
  obtain ⟨a, ha, hat⟩ := hleft
  set s : ℝ := (a + (t : ℝ)) / 2 with hs
  have has : a < s := by rw [hs]; linarith
  have hst : s < t := by rw [hs]; linarith
  have hsI : s ∈ I := hI.out ha t.2 ⟨has.le, hst.le⟩
  set Tm : ℝ≥0 := Real.toNNReal ((x₀.time : ℝ) - s) with hTm
  have hTmc : ((Tm : ℝ)) = (x₀.time : ℝ) - s := Real.coe_toNNReal _ (by linarith)
  have hbase : (x₀.time : ℝ) - Tm ∈ I := by
    rw [hTmc, sub_sub_cancel]
    exact hsI
  have hbs : (x₀.time : ℝ) - Tm = s := by rw [hTmc, sub_sub_cancel]
  let U : ℕ → Set F.SpaceTime := fun A =>
    {z | (z.time : ℝ) < x₀.time} ∩ F.parabolicNeighborhood x₀ (A : ℝ≥0) Tm 0 hbase
  refine ⟨U, fun x => ?_, fun A => ?_⟩
  · have hle : (⟨(x₀.time : ℝ) - Tm, hbase⟩ : I) ≤ t := by
      change (x₀.time : ℝ) - Tm ≤ t
      rw [hbs]
      exact hst.le
    have hx₀le : (⟨(x₀.time : ℝ) - Tm, hbase⟩ : I) ≤ x₀.time := by
      change (x₀.time : ℝ) - Tm ≤ x₀.time
      linarith [Tm.coe_nonneg]
    have hfin := F.kernelProbability_wassersteinOnePrimal_ne_top hF
      ⟨(x₀.time : ℝ) - Tm, hbase⟩ x₀.time t hx₀le hle x₀.point x
    obtain ⟨A, hA⟩ := ENNReal.exists_nat_gt hfin
    refine ⟨A, htx, hle, by simpa using htx.le, ?_⟩
    simpa using hA
  · refine ⟨a, s - a, ha, by linarith, ?_, fun η hη => ?_⟩
    · rintro z ⟨-, hz, -⟩
      have hz' : (x₀.time : ℝ) - Tm ≤ z.time := hz
      linarith
    set ε : ℝ := min η (Real.sqrt (s - a)) with hε
    have hε0 : 0 < ε := lt_min hη (Real.sqrt_pos.2 (by linarith))
    have hεη : ε ≤ η := min_le_left _ _
    have hε2 : ε ^ 2 ≤ s - a := by
      have h1 : ε ≤ Real.sqrt (s - a) := min_le_right _ _
      have h2 : ε ^ 2 ≤ Real.sqrt (s - a) ^ 2 := pow_le_pow_left₀ hε0.le h1 2
      rwa [Real.sq_sqrt (by linarith)] at h2
    have hmargin : (x₀.time : ℝ) - Tm - ε ^ 2 ∈ I := by
      rw [hbs]
      exact hI.out ha hsI ⟨by linarith, by nlinarith⟩
    obtain ⟨r₀, C₀, hr₀, hC₀, hc⟩ := hcov A Tm hbase ε hε0 hmargin
    refine ⟨min r₀ 1, C₀, lt_min hr₀ one_pos, hC₀, fun r hr => ?_⟩
    have hr0 : (0 : ℝ) < r := hr.1
    have hr1 : (r : ℝ) ≤ 1 := hr.2.trans (min_le_right _ _)
    obtain ⟨c, hcsub, hcard, hcover⟩ := hc r ⟨hr0, hr.2.trans (min_le_left _ _)⟩
    refine ⟨c, ?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨⟨hqt, hqr⟩, hqP⟩ := hcsub hq
      exact ⟨hqr, hqt, hqP⟩
    · refine hcard.trans (mul_le_mul_of_nonneg_left ?_ hC₀)
      exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
    · rintro z ⟨hzt, hzP⟩ hzr
      exact hcover z ⟨⟨hzt, hzr⟩, hzP⟩

end Bamler.MetricFlow
