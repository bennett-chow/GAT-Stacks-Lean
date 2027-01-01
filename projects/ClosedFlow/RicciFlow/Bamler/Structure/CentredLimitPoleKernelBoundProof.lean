/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartFamilyPStarRadiusProof
import RicciFlow.Bamler.MetricFlow.KernelTransportFinite
import RicciFlow.Bamler.MetricFlow.ParabolicTopology

/-! # Child (α1): the limit-side bound of the kernels of a compact set against the pole

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex` line 7129 (`Lem_conv_P_star`), with the
`P*` neighbourhoods of `subsec_parabo_nbhd` (line 1769); Bamler II, arXiv:2008.09298v2,
Definition 3.30 and Lemma 3.36 (`H_n`-concentration, parabolic neighbourhoods).

* `kernelProbability_wassersteinOnePrimal_bounded_of_isCompact` (generic, any `H`-concentrated
  metric flow): for a base time `s` before every time of a compact `S`, the primal `W₁`
  distances `d_{W₁}^{s}(μ, ν_{x; s})`, `x ∈ S`, to a fixed backward kernel `μ` are bounded.
  The past kernel balls `{x : s < t(x), d_{W₁}^{s}(μ, ν_{x; s}) < A}` are open
  (`isOpen_pastKernelBall`), increase with `A`, and cover `S` since every such distance is
  finite (`kernelProbability_wassersteinOnePrimal_ne_top`); one of them contains `S`.
* `centredLimitPole_time_floor`: a compact set with times in `(-1, 0)` has a time floor
  `r ∈ (-1, 0)` strictly below all its times (continuity of time).
* `centredLimitPoleKernelBound`: the frozen `CentredLimitPoleKernelBoundStatement`
  (`CentredChartFamilyPStarRadiusProof.lean`), from `IsLimitRowSlabLimit` (`R.times = Iic 0`,
  `H_n`-concentration via `CompactnessBounds`, `R.HasSingletonSlice 0`).

No `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, Nash-transfer,
`NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity, `prop161_frontier`,
`cor162_canonical_frontier`, all-`φ` or all-`Δ` binder, `CentredPastRadiusFloor`,
`WindowCurvatureBound`, `Enlarged*` or `CurvatureDecay` input is used.
-/

set_option autoImplicit false
noncomputable section

universe u uE

open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal Topology

namespace RicciFlow.Bamler.Structure

/-- **Bounded kernel distances on a compact set** (Bamler II, Lemma 3.36 route). In an
`H`-concentrated metric flow, for a fixed backward kernel `μ = ν_{o; s}` and a compact set `S`
of points after `s`, `d_{W₁}^{s}(μ, ν_{x; s}) ≤ Λ` on `S` for one finite `Λ`. -/
theorem kernelProbability_wassersteinOnePrimal_bounded_of_isCompact {I : Set ℝ}
    (F : Bamler.MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (s t : I) (hst : s ≤ t)
    (o : F.Slice t) (S : Set F.SpaceTime) (hS : IsCompact S) (hSs : ∀ x ∈ S, s < x.time) :
    ∃ Λ : ℝ≥0, ∀ x ∈ S, ∀ h : s ≤ x.time,
      wassersteinOnePrimal (F.kernelProbability s t hst o)
        (F.kernelProbability s x.time h x.point) ≤ (Λ : ℝ≥0∞) := by
  have hcov : S ⊆ ⋃ A : ℕ, F.pastKernelBall s (F.kernelProbability s t hst o) (A : ℝ≥0) := by
    intro x hx
    have hfin := F.kernelProbability_wassersteinOnePrimal_ne_top hF s t x.time hst
      (hSs x hx).le o x.point
    obtain ⟨A, hA⟩ := exists_nat_gt (wassersteinOnePrimal (F.kernelProbability s t hst o)
      (F.kernelProbability s x.time (hSs x hx).le x.point)).toReal
    have hlt : wassersteinOnePrimal (F.kernelProbability s t hst o)
        (F.kernelProbability s x.time (hSs x hx).le x.point) < (A : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]
      exact (ENNReal.lt_ofReal_iff_toReal_lt hfin).2 hA
    refine mem_iUnion.2 ⟨A, hSs x hx, ?_⟩
    exact_mod_cast hlt
  have hdir : Directed (· ⊆ ·)
      (fun A : ℕ => F.pastKernelBall s (F.kernelProbability s t hst o) (A : ℝ≥0)) := by
    intro a b
    refine ⟨max a b, ?_, ?_⟩
    · rintro x ⟨hx, hlt⟩
      exact ⟨hx, hlt.trans_le (by exact_mod_cast le_max_left a b)⟩
    · rintro x ⟨hx, hlt⟩
      exact ⟨hx, hlt.trans_le (by exact_mod_cast le_max_right a b)⟩
  obtain ⟨N, hN⟩ := hS.elim_directed_cover
    (fun A : ℕ => F.pastKernelBall s (F.kernelProbability s t hst o) (A : ℝ≥0))
    (fun A => F.isOpen_pastKernelBall s _ _) hcov hdir
  refine ⟨N, fun x hx h => ?_⟩
  obtain ⟨_, hlt⟩ := hN hx
  exact hlt.le

/-- **A time floor below a compact set.** If every point of a compact `S` has time in
`(-1, 0)`, some `r ∈ (-1, 0)` is strictly below every time of `S` (time is continuous). -/
theorem centredLimitPole_time_floor {I : Set ℝ} (F : Bamler.MetricFlow.{u} I)
    (S : Set F.SpaceTime) (hS : IsCompact S)
    (hSt : ∀ x ∈ S, -1 < (x.time : ℝ) ∧ (x.time : ℝ) < 0) :
    ∃ r : ℝ, -1 < r ∧ r < 0 ∧ ∀ x ∈ S, r < (x.time : ℝ) := by
  rcases S.eq_empty_or_nonempty with hE | hne
  · exact ⟨-1 / 2, by norm_num, by norm_num, by simp [hE]⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn hne F.continuous_time.continuousOn
    obtain ⟨h1, h2⟩ := hSt x₀ hx₀
    refine ⟨((x₀.time : ℝ) - 1) / 2, by linarith, by linarith, fun x hx => ?_⟩
    have h3 : (x₀.time : ℝ) ≤ x.time := isMinOn_iff.1 hmin x hx
    linarith

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (α1), proved: `CentredLimitPoleKernelBoundStatement`.** Take `r` from
`centredLimitPole_time_floor` (times of `S ⊆ ℛ*` lie in `(-1, 0)`), the unique point `o` of the
time-`0` slice (`R.HasSingletonSlice 0`), and `Λ₁` from
`kernelProbability_wassersteinOnePrimal_bounded_of_isCompact` with the `H_n`-concentration of
`R` (`CompactnessBounds` in `IsLimitRowSlabLimit`). -/
theorem centredLimitPoleKernelBound : CentredLimitPoleKernelBoundStatement.{u} E := by
  intro _ _ A X e y w T₀ L z p B δ D h Y hent φ R C hlim M _ hI hIn hcompat S hSc hSsub
  have hR : R.times = Iic 0 := hlim.2.1
  have hconc := (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated
  obtain ⟨h0, hsub⟩ := hlim.2.2.2.2.1
  have hSt : ∀ x ∈ S, -1 < (x.time : ℝ) ∧ (x.time : ℝ) < 0 := by
    intro x hx
    obtain ⟨hsw, -⟩ := hSsub hx
    exact hsw
  obtain ⟨r, hr1, hr0, hrS⟩ := centredLimitPole_time_floor R.flow S hSc hSt
  let r' : R.times := ⟨r, by rw [hR]; exact hr0.le⟩
  let t0 : R.times := ⟨0, h0⟩
  obtain ⟨pt⟩ := R.nonempty_slice t0
  have hrt0 : r' ≤ t0 := Subtype.coe_le_coe.1 hr0.le
  obtain ⟨Λ, hΛ⟩ := kernelProbability_wassersteinOnePrimal_bounded_of_isCompact R.flow hconc r'
    t0 hrt0 pt S hSc (fun x hx => Subtype.coe_lt_coe.1 (hrS x hx))
  refine ⟨r', hr1, fun x hx => Subtype.coe_lt_coe.1 (hrS x hx), Λ, ?_⟩
  rintro ⟨⟨t, ht⟩, q⟩ hot x hx h₁ h₂
  change t = 0 at hot
  subst hot
  have hq : q = pt := @Subsingleton.elim _ hsub q pt
  subst hq
  exact hΛ x hx h₂

end RicciFlow.Bamler.Structure
