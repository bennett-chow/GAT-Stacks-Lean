/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashSmallScaleNullAeSubseqProof
import RicciFlow.Bamler.Structure.ParabolicCoverNullity
import RicciFlow.Bamler.MetricFlow.SublevelCoverCore
import RicciFlow.Bamler.MetricFlow.KernelTransportFinite
import RicciFlow.Bamler.MetricFlow.MeasureZeroSubsets

/-! # Child 2 of the subsequence null child, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_SS_dimension_bound_limit` (b)
(l.4996, proof l.5017) at `Δ = 1`, in the general setting of `NashRowRadiusNullAeStatement'`
(`NashSmallScaleNullAeSubseqProof.lean`): (b) follows from (a) at `Δ = 1`, i.e.
`Prop_cover_sublevel_tdrrm` (l.4931–4945) for `r̃ = R`, and `Lem_nu_Pstar_bound` (l.4668–4673).

* `NashRowPoleMassBandStatement' E` (**child M**): `Lem_nu_Pstar_bound` for the limit pole flow
  `μ_∞`, with one constant on a whole time band `s ≤ v < t'` below a later limit time `t'` (the
  band form of the proved `nashRowPoleMass'`, whose constant depends on the time).
* `NashRowRadiusPoleCoverOneStatement' E` (**child K**): Proposition 15.26 at `Δ = 1` for every
  curvature scale `R` (`IsNashRowRadius`), at every pole `x₀` below a later limit time
  (`PoleSublevelCover`, the conclusion shape of the Δ ≥ 3 children U1/U2 of B2).
* `nashRowRadiusNullAe'_of_children` (**proved**): for rational bands `[p, q]` with `q < 𝔱(z)`
  and an earlier limit time below `p`, the pieces `P*(x₀; A, 𝔱(x₀) - b) ∩ {𝔱 < 𝔱(x₀)}` with
  `x₀` between `q` and `𝔱(z)` exhaust every slice of the band (finite `W₁`-distances in the
  `H`-concentrated limit); the a.e. branch of `radius_zero_local_nullity_of_sublevel_covers`
  (`η = ε < 1 = Δ`) makes `μ_{∞,s}({R = 0}_s) = 0` for a.e. `s` in the band; the left-open times
  and the countable union of bands give a.e. `s < 𝔱(z)`; Definition 3.19
  (`measure_eq_zero_iff_isMeasureZeroSubset`) passes to `ν_{z;s}`.

No `NashRowStarCoverStatement'`, `NashTransferCoreStatement'`, B/B1/B1-ii, Lem_tdrrm (g) or
any file of the hstar sweep is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open MeasureTheory.ProbabilityMeasure
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

variable (E) in
/-- **Child M: `Lem_nu_Pstar_bound` on a time band, primed rows** (l.4668–4673). In the setting
of `NashRowRadiusNullAeStatement'`, for a limit time `t'`, a band end `v < t'`, an earlier limit
time `a` and a margin `σ > 0`, ONE constant `C` bounds the `μ_{∞,s}`-mass of the slice at every
time `s ≤ v` of every `P*(q; r)` with `t(q) ≥ a + σ`, `r² ≤ σ / 4`, by `C r^n`, `n = dim E`.

*Why true.* The proof of `nashRowPoleMass'` (`NashRowPoleMass.lean`) at the time `s`: the slice is
empty unless `s ∈ [t(q) - r², t(q) + r²] ⊆ [a + 3σ/4, ∞)`, so only `s ∈ [a + σ/2, v]` matter.
There the Nash floor `Y = Y₀ + poleNashLossBound n a s T τ₀` and the constant
`transportSliceKernelMassConstant n Y (T - s) (s - a) ((t' - s)/2) 3 2 3 1` are bounded uniformly
(`T - s ≤ T - a`, `s - a ≥ σ/2`, `t' - s ≥ t' - v > 0`); Bamler's constant is
`C(Y₀, τ₀, A, T)`, independent of the time. Size: 80-150 lines (port plus constant monotonicity). -/
def NashRowPoleMassBandStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ),
    Setting P C W (bamlerHn (Module.finrank ℝ E)) →
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ (v t' : ℝ), t' ∈ (P none).times → v < t' →
    ∀ a ∈ (P none).times, ∀ σ : ℝ, 0 < σ → ∃ Cmass : ℝ, 0 < Cmass ∧
      ∀ q : (P none).flow.SpaceTime, a + σ ≤ (q.time : ℝ) →
      ∀ s : (P none).times, (s : ℝ) ≤ v →
      ∀ r : ℝ≥0, (r : ℝ) ^ 2 ≤ σ / 4 →
        ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ (P none).times,
          ((P none).conjugate.probability s : Measure ((P none).flow.Slice s))
            {y | (⟨s, y⟩ : (P none).flow.SpaceTime) ∈
              (P none).flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb} ≤
            ENNReal.ofReal (Cmass * (r : ℝ) ^ (Module.finrank ℝ E))

variable (E) in
/-- **Child K: Proposition 15.26 at `Δ = 1` for a curvature scale, at a pole**
(`Prop_cover_sublevel_tdrrm`, l.4931–4945, with `Prop_prelim_quanti_strat_XX`, l.4909–4925, at
`k = n + 1`; Assumption 15.6 at `Δ = 1` is `canonicalSplittingRegularity_one`). In the setting of
`NashRowRadiusNullAeStatement'`, for every curvature scale `R` (`IsNashRowRadius`) and every
limit point `x₀` below a later limit time, `{𝔱 < 𝔱(x₀), R ≤ r} ∩ P*(x₀; A, T⁻, 0)` is covered by
at most `C₀ r^{-n-1-ε}` cells `P*(q; r)` centred in it (`PoleSublevelCover … 1 x₀`).

*Why true.* The printed argument of B2 (`NashRowRadiusSublevelCoverOfUpperStatement'`, proved for
`3 ≤ Δ ≤ n + 2` over U1/U2) at `Δ = 1`, `m = n + 1`: off the sequence stratum
`𝒮̃^{ε, n+1}_{σ', ε}` some `X → z` is frequently selfsimilar and strongly `(n+2)`-split or
selfsimilar, static and strongly `n`-split at scales in `(σ', ε)`, so `r_Rm(X_k) ≥ c σ'`
frequently (Assumption 15.6 at `Δ = 1`, uniform Nash floor at the row points from the pole
bound and bounded pole times, Bamler I Cor. 5.11); as `R z = lim r_Rm(X_k)` along EVERY such
sequence, `R z ≥ c σ'`. So `{R ≤ r}` lies in the stratum, covered by `C r^{-n-1-ε}` cells
(Prop 15.24(b) at `m = n + 1`, Bamler I basic covering). No `hIn` is needed: the rows enter only
through a tail (shift by `N`, `comp_strictMono`). The limit-row form at `Δ = 1` is the proved
`thm1528FullSublevelCoverPole` route (`thm1528StarCoverPoleOne`). Size: 300-500 lines (port
U1 to `m = n + 1` and U2 to `Δ = 1`, or extend their `3 ≤ Δ` / `m < n` guards; split first). -/
def NashRowRadiusPoleCoverOneStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ),
    Setting P C W (bamlerHn (Module.finrank ℝ E)) →
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ R : (P none).flow.SpaceTime → ℝ≥0∞, IsNashRowRadius C W ρ R →
    ∀ x₀ : (P none).flow.SpaceTime, (∃ b ∈ (P none).times, (x₀.time : ℝ) < b) →
      (P none).flow.PoleSublevelCover R (Module.finrank ℝ E) 1 x₀

/-- **Child 2 (`NashRowRadiusNullAeStatement'`) over children M and K** (l.5017). -/
theorem nashRowRadiusNullAe'_of_children (hmass : NashRowPoleMassBandStatement'.{u} E)
    (hcov : NashRowRadiusPoleCoverOneStatement'.{u} E) :
    NashRowRadiusNullAeStatement'.{u} E := by
  intro I P A C W hS τ₀ Y₀ hτ₀ ρ hTop R hR z
  classical
  have hord : (P none).times.OrdConnected := hS.ordConnected_times none
  have hconc := hS.hConcentrated none
  -- one band `[u, v]` below `𝔱(z)`, with an earlier limit time `a < u`
  have hband : ∀ (a u v : ℝ), a ∈ (P none).times → a < u → u ≤ v → v < (z.time : ℝ) →
      ∃ G : Set ℝ, MeasurableSet G ∧ volume Gᶜ = 0 ∧
        ∀ s : (P none).times, (s : ℝ) ∈ Icc u v → (s : ℝ) ∈ G →
          ((P none).conjugate.probability s : Measure ((P none).flow.Slice s))
            {y | R (⟨s, y⟩ : (P none).flow.SpaceTime) = 0} = 0 := by
    intro a u v ha hau huv hvz
    set w : ℝ := (v + (z.time : ℝ)) / 2 with hw
    have hvw : v < w := by rw [hw]; linarith
    have hwz : w < (z.time : ℝ) := by rw [hw]; linarith
    have hwI : w ∈ (P none).times := hord.out ha z.time.2 ⟨by linarith, hwz.le⟩
    obtain ⟨p⟩ : Nonempty ((P none).flow.Slice ⟨w, hwI⟩) :=
      ((P none).conjugate.probability ⟨w, hwI⟩).nonempty
    let x₀ : (P none).flow.SpaceTime := ⟨⟨w, hwI⟩, p⟩
    have hx₀ : (x₀.time : ℝ) = w := rfl
    set b : ℝ := (a + u) / 2 with hb
    have hab : a < b := by rw [hb]; linarith
    have hbu : b < u := by rw [hb]; linarith
    set Tm : ℝ≥0 := Real.toNNReal (w - b) with hTm
    have hTmc : (Tm : ℝ) = w - b := Real.coe_toNNReal _ (by linarith)
    have hbase : (x₀.time : ℝ) - Tm ∈ (P none).times := by
      rw [hx₀, hTmc, sub_sub_cancel]; exact hord.out ha hwI ⟨hab.le, by linarith⟩
    set ε : ℝ := min (1 / 2) ((u - a) / 2) with hε
    have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
    have hεh : ε ≤ 1 / 2 := min_le_left _ _
    have hεu : ε ≤ (u - a) / 2 := min_le_right _ _
    have hε1 : ε < ((1 : ℕ) : ℝ) := by push_cast; linarith
    have hmargin : (x₀.time : ℝ) - Tm - ε ^ 2 ∈ (P none).times := by
      rw [hx₀, hTmc, sub_sub_cancel]
      have hsq : ε ^ 2 ≤ (u - a) / 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hεu hε0.le,
          mul_le_mul_of_nonneg_right hεh (by linarith : (0 : ℝ) ≤ (u - a) / 2)]
      exact hord.out ha hwI ⟨by linarith, by nlinarith [sq_nonneg ε]⟩
    obtain ⟨Cm, hCm, hm⟩ :=
      hmass P C W hS τ₀ Y₀ hτ₀ ρ hTop v z.time z.time.2 hvz a ha (b - a) (by linarith)
    let U : ℕ → Set (P none).flow.SpaceTime := fun N =>
      {z' | (z'.time : ℝ) < x₀.time} ∩
        (P none).flow.parabolicNeighborhood x₀ (N : ℝ≥0) Tm 0 hbase
    have hUt : ∀ N, ∀ z' ∈ U N, a + (b - a) ≤ (z'.time : ℝ) := by
      rintro N z' ⟨-, hlo, -, -⟩
      have h' : (x₀.time : ℝ) - Tm ≤ (z'.time : ℝ) := hlo
      rw [hx₀, hTmc] at h'
      linarith
    have hpiece : ∀ N : ℕ, ∃ G : Set ℝ, MeasurableSet G ∧ volume Gᶜ = 0 ∧
        ∀ s : (P none).times, (s : ℝ) ∈ Icc u v → (s : ℝ) ∈ G →
          ((P none).conjugate.probability s : Measure ((P none).flow.Slice s))
            {y | (⟨s, y⟩ : (P none).flow.SpaceTime) ∈ U N ∧
              R (⟨s, y⟩ : (P none).flow.SpaceTime) = 0} = 0 := by
      intro N
      obtain ⟨r₀, C₀, hr₀, hC₀, hc⟩ :=
        hcov P C W hS τ₀ Y₀ hτ₀ ρ hTop R hR x₀ ⟨z.time, z.time.2, by rw [hx₀]; exact hwz⟩
          (N : ℝ≥0) Tm hbase ε hε0 hmargin
      exact (radius_zero_local_nullity_of_sublevel_covers (P none).flow (P none).conjugate
        (n := Module.finrank ℝ E) (Δ := 1) (u := u) (v := v) hord ha
        (by linarith : (0 : ℝ) < b - a) hr₀ hC₀ hCm hε0 hε1 R (U N)
        (fun q hq s hs r hr => hm q (hUt N q hq) s hs.2 r hr) (hUt N)
        (fun r hr => by
          obtain ⟨c, hcsub, hcard, hcov'⟩ := hc r hr
          refine ⟨c, fun q hq => ⟨⟨(hcsub hq).1.1, (hcsub hq).2⟩, (hcsub hq).1.2⟩, hcard, ?_⟩
          intro z' hz' hzr
          exact hcov' z' ⟨⟨hz'.1, hzr⟩, hz'.2⟩)).1
    choose G hG hGc hGnull using hpiece
    refine ⟨⋂ N, G N, MeasurableSet.iInter hG, ?_, fun s hs hsG => ?_⟩
    · rw [compl_iInter]
      exact measure_iUnion_null hGc
    refine measure_mono_null (t := ⋃ N : ℕ, {y | (⟨s, y⟩ : (P none).flow.SpaceTime) ∈ U N ∧
        R (⟨s, y⟩ : (P none).flow.SpaceTime) = 0}) ?_
      (measure_iUnion_null fun N => hGnull N s hs (mem_iInter.1 hsG N))
    intro y hy
    have hy0 : (⟨(x₀.time : ℝ) - Tm, hbase⟩ : (P none).times) ≤ s := by
      change (x₀.time : ℝ) - Tm ≤ s
      rw [hx₀, hTmc]
      linarith [hs.1]
    have hfin := kernelProbability_wassersteinOnePrimal_ne_top (P none).flow hconc
      ⟨(x₀.time : ℝ) - Tm, hbase⟩ x₀.time s (sub_le_self _ Tm.coe_nonneg) hy0 x₀.point y
    obtain ⟨N, hN⟩ := exists_nat_gt (wassersteinOnePrimal
      ((P none).flow.kernelProbability ⟨(x₀.time : ℝ) - Tm, hbase⟩ x₀.time
        (sub_le_self _ Tm.coe_nonneg) x₀.point)
      ((P none).flow.kernelProbability ⟨(x₀.time : ℝ) - Tm, hbase⟩ s hy0 y)).toReal
    have hlt' : wassersteinOnePrimal
        ((P none).flow.kernelProbability ⟨(x₀.time : ℝ) - Tm, hbase⟩ x₀.time
          (sub_le_self _ Tm.coe_nonneg) x₀.point)
        ((P none).flow.kernelProbability ⟨(x₀.time : ℝ) - Tm, hbase⟩ s hy0 y) <
          (N : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]
      exact (ENNReal.lt_ofReal_iff_toReal_lt hfin).2 hN
    have hsw : (s : ℝ) < x₀.time := by rw [hx₀]; linarith [hs.2]
    refine mem_iUnion.2 ⟨N, ⟨hsw, hy0, ?_, ?_⟩, hy⟩
    · change (s : ℝ) ≤ (x₀.time : ℝ) + ((0 : ℝ≥0) : ℝ)
      simp only [NNReal.coe_zero, add_zero]
      exact hsw.le
    · exact_mod_cast hlt'
  -- rational bands
  have hrat : ∀ p : ℚ × ℚ, ∃ G : Set ℝ, MeasurableSet G ∧ volume Gᶜ = 0 ∧
      ((∃ a ∈ (P none).times, a < (p.1 : ℝ)) → (p.1 : ℝ) ≤ p.2 → (p.2 : ℝ) < z.time →
        ∀ s : (P none).times, (s : ℝ) ∈ Icc (p.1 : ℝ) p.2 → (s : ℝ) ∈ G →
          ((P none).conjugate.probability s : Measure ((P none).flow.Slice s))
            {y | R (⟨s, y⟩ : (P none).flow.SpaceTime) = 0} = 0) := by
    intro p
    by_cases hp : (∃ a ∈ (P none).times, a < (p.1 : ℝ)) ∧ (p.1 : ℝ) ≤ p.2 ∧
        (p.2 : ℝ) < z.time
    · obtain ⟨⟨a, ha, hap⟩, h12, h2z⟩ := hp
      obtain ⟨G, hG, hGc, hGn⟩ := hband a p.1 p.2 ha hap h12 h2z
      exact ⟨G, hG, hGc, fun _ _ _ => hGn⟩
    · exact ⟨univ, MeasurableSet.univ, by simp, fun h1 h2 h3 => (hp ⟨h1, h2, h3⟩).elim⟩
  choose G hG hGc hGn using hrat
  have hcompl : volume (⋂ p, G p)ᶜ = 0 := by
    rw [compl_iInter]
    exact measure_iUnion_null hGc
  have hae : ∀ᵐ s : ℝ, s ∈ ⋂ p, G p := ae_iff.2 hcompl
  filter_upwards [hae] with s hsG hs hlt
  obtain ⟨a, haI, has⟩ := hS.leftOpen none s ((P none).subset hs)
  have ha : a ∈ (P none).times := hS.fullyDefined none haI
  obtain ⟨q₁, hq₁a, hq₁s⟩ := exists_rat_btwn has
  obtain ⟨q₂, hq₂s, hq₂z⟩ := exists_rat_btwn hlt
  have hnull := hGn (q₁, q₂) ⟨a, ha, hq₁a⟩ (hq₁s.le.trans hq₂s.le) hq₂z ⟨s, hs⟩
    ⟨hq₁s.le, hq₂s.le⟩ (mem_iInter.1 hsG _)
  exact ((P none).conjugate.measure_eq_zero_iff_isMeasureZeroSubset
    (show (⟨s, hs⟩ : (P none).times) < z.time from hlt) _).1 hnull z.time hlt z.point

end RicciFlow.Bamler.Structure
