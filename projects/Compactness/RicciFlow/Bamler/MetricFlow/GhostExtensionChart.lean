/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.GhostExtension
import RicciFlow.Bamler.MetricFlow.RegularChartMeasureExamples
import RicciFlow.Bamler.MetricFlow.FlowBoxHeatExamples
import RicciFlow.Bamler.MetricFlow.Lemma923ChartAssemblyExamples
import RicciFlow.MeasureTheory.WassersteinOne.IsometryAmbient

/-!
# The ghost line is a dimension-0 regular chart

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 9.12
(TeX l.4969–4990), Claim 9.12.1 and the base-time step of its proof (TeX l.5076–5080). Plan:
scout S-GS; flow: S-TI3/V-TI3.

If every row of `G` from a time at most `2 r²` later stays `W₁`-far (`≥ r`) from `m`
(`GhostRowSeparated`), the ghost line `t ↦ (t, a_t)` of `ghostExtension G m D hdiam` is an open
embedding of `ℝ⁰ × I` (`isOpenEmbedding_ghostLine`): all ghost rows at a base time are the same
measure `m_b`, while an old point in a small `P*`-ball around `(t, a_t)` would need a row
`W₁`-close to `m_b`. With the constancy of heat flows and the masslessness of conjugate heat flows
along the ghost line (`GhostExtension`), this gives the regular chart `ghostChart` of dimension
`0` over all of `I` (Definition 9.11 (2)–(5)).

Every theorem here is **P**.
-/

open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ}

open GhostSlice

/-- **Ghost-row separation** (plan S-GS; Thm 9.12, Claim 9.12.1, TeX l.5076–5080): every row of
`G` from a time `c ≤ b + 2 r²` has `W₁`-distance at least `r` from `m_b`. -/
def GhostRowSeparated (G : MetricFlow.{u} I) (m : G.ConjugateHeatFlow) (r : ℝ≥0) : Prop :=
  ∀ (b c : I) (hbc : b ≤ c) (y : G.Slice c), (c : ℝ) - b ≤ 2 * (r : ℝ) ^ 2 →
    (r : ℝ≥0∞) ≤ ProbabilityMeasure.wassersteinOnePrimal (m.probability b)
      (G.kernelProbability b c hbc y)

section Rows

variable (G : MetricFlow.{u} I) (m : G.ConjugateHeatFlow) (D : ℝ) [Fact (0 < D)]
  (hdiam : ∀ t (x y : G.Slice t), dist x y ≤ D)

/-- Ghost rows as probability measures (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
theorem kernelProbability_ghostPoint {s t : I} (hst : s ≤ t) (h : (s : ℝ) < t) :
    (ghostExtension G m D hdiam).kernelProbability s t hst (ghostPoint G m D hdiam t) =
      (m.probability s).map (old D) :=
  Subtype.ext (ghostRow_ghost_of_lt (G := G) (m := m) hst h)

/-- Old rows as probability measures (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
theorem kernelProbability_old {s t : I} (hst : s ≤ t) (x : G.Slice t) :
    (ghostExtension G m D hdiam).kernelProbability s t hst (old D x) =
      (G.kernelProbability s t hst x).map (old D) :=
  rfl

end Rows

section Chart

variable (G : MetricFlow.{0} I) (m : G.ConjugateHeatFlow) (D : ℝ) [Fact (0 < D)]
  (hdiam : ∀ t (x y : G.Slice t), dist x y ≤ D)

/-- **Condition (2) for the ghost line** (Def 9.11 (2); Thm 9.12, Claim 9.12.1, TeX
l.4969–4990; plan S-GS): `(y, t) ↦ (t, a_t)` is an open embedding of `ℝ⁰ × I` into space-time,
for an interval `I` without a least element and separated ghost rows. -/
theorem isOpenEmbedding_ghostLine (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (hsep : ∃ r : ℝ≥0, 0 < r ∧ GhostRowSeparated G m r) :
    IsOpenEmbedding fun p : onePointChart.Carrier × I =>
      (⟨⟨(p.2 : ℝ), p.2.2⟩, ghostPoint G m D hdiam ⟨(p.2 : ℝ), p.2.2⟩⟩ :
        (ghostExtension G m D hdiam).SpaceTime) := by
  have hsub : Subsingleton onePointChart.Carrier :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
  obtain ⟨r₀, hr₀, hsep⟩ := hsep
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · -- Continuity: ghost rows at one base time are all `m_b`.
    rw [continuous_def]
    intro U hU
    rw [isOpen_iff_mem_nhds]
    intro p hp
    obtain ⟨r, hr, hUr⟩ := (isOpen_natural_iff _ U).1 hU _ hp
    obtain ⟨s, hs, hsp⟩ := hIl p.2 p.2.2
    set r' : ℝ≥0 := min r ⟨Real.sqrt ((p.2 : ℝ) - s), Real.sqrt_nonneg _⟩ with hr'def
    have hr' : 0 < r' := lt_min hr (Real.sqrt_pos.2 (sub_pos.2 hsp))
    have hr2 : (0 : ℝ) < ((r' ^ 2 : ℝ≥0) : ℝ) := by
      have : (0 : ℝ) < r' := hr'
      simp only [NNReal.coe_pow]
      positivity
    have hr2s : ((r' ^ 2 : ℝ≥0) : ℝ) ≤ (p.2 : ℝ) - s := by
      have h1 : (r' : ℝ) ≤ Real.sqrt ((p.2 : ℝ) - s) := by
        exact_mod_cast min_le_right r _
      rw [NNReal.coe_pow]
      calc (r' : ℝ) ^ 2 ≤ Real.sqrt ((p.2 : ℝ) - s) ^ 2 :=
            pow_le_pow_left₀ r'.coe_nonneg h1 2
        _ = (p.2 : ℝ) - s := Real.sq_sqrt (sub_nonneg.2 hsp.le)
    have hb : (p.2 : ℝ) - ((r' ^ 2 : ℝ≥0) : ℝ) ∈ I :=
      hI.out hs p.2.2 ⟨by linarith, by linarith⟩
    filter_upwards [((continuous_subtype_val.comp continuous_snd).tendsto p).eventually
      (Metric.ball_mem_nhds _ hr2)] with q hq
    simp only [Function.comp_apply, Real.dist_eq, abs_lt] at hq
    have hpb : ((⟨_, hb⟩ : I) : ℝ) < p.2 := by
      change (p.2 : ℝ) - _ < p.2
      linarith
    have hqb : ((⟨_, hb⟩ : I) : ℝ) < q.2 := by
      change (p.2 : ℝ) - _ < q.2
      linarith [hq.1]
    refine hUr r' hr' (min_le_left _ _) hb ⟨hqb.le, ?_, ?_⟩
    · change (q.2 : ℝ) ≤ p.2 + ((r' ^ 2 : ℝ≥0) : ℝ)
      linarith [hq.2]
    · rw [kernelProbability_ghostPoint G m D hdiam _ hpb,
        kernelProbability_ghostPoint G m D hdiam _ hqb]
      exact (ProbabilityMeasure.wassersteinOnePrimal_self _).trans_lt (by exact_mod_cast hr')
  · -- Injectivity: `ℝ⁰` is a point.
    intro p q hpq
    have ht : (p.2 : ℝ) = q.2 :=
      congrArg (fun z : (ghostExtension G m D hdiam).SpaceTime => (z.time : ℝ)) hpq
    exact Prod.ext (Subsingleton.elim _ _) (Subtype.ext ht)
  · -- Openness: an old point near `(t, a_t)` would have a row `W₁`-close to `m_b`.
    intro W hW
    rw [isOpen_natural_iff]
    rintro _ ⟨p, hpW, rfl⟩
    obtain ⟨u, v, -, hv, hpu, hpv, huv⟩ := isOpen_prod_iff.1 hW p.1 p.2 hpW
    obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv p.2 hpv
    set ρ : ℝ≥0 := ⟨Real.sqrt (ε / 2), Real.sqrt_nonneg _⟩ with hρdef
    have hρ : 0 < ρ := Real.sqrt_pos.2 (by positivity)
    have hρ2 : (ρ : ℝ) ^ 2 = ε / 2 := Real.sq_sqrt (by positivity)
    refine ⟨min r₀ ρ, lt_min hr₀ hρ, fun r' hr' hle hb => ?_⟩
    rintro ⟨c, pt⟩ ⟨hbc, hcu, hcost⟩
    have hr'2 : (0 : ℝ) < ((r' ^ 2 : ℝ≥0) : ℝ) := by
      have : (0 : ℝ) < r' := hr'
      simp only [NNReal.coe_pow]
      positivity
    have hle₀ : (r' : ℝ) ≤ r₀ := by exact_mod_cast hle.trans (min_le_left _ _)
    have hleρ : (r' : ℝ) ≤ ρ := by exact_mod_cast hle.trans (min_le_right _ _)
    have hbc' : (p.2 : ℝ) - ((r' ^ 2 : ℝ≥0) : ℝ) ≤ c := hbc
    change (c : ℝ) ≤ p.2 + ((r' ^ 2 : ℝ≥0) : ℝ) at hcu
    simp only [NNReal.coe_pow] at hbc' hcu hr'2
    have hpb : ((⟨_, hb⟩ : I) : ℝ) < p.2 := by
      change (p.2 : ℝ) - ((r' ^ 2 : ℝ≥0) : ℝ) < p.2
      simp only [NNReal.coe_pow]
      linarith
    rw [kernelProbability_ghostPoint G m D hdiam _ hpb] at hcost
    obtain rfl | ⟨z, rfl⟩ := eq_ghost_or_exists_eq_old (α := G.Slice c) (D := D) pt
    · -- A ghost point near `(t, a_t)` is on the ghost line near `t`.
      refine ⟨(p.1, c), huv ⟨hpu, hεv ?_⟩, rfl⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have hsq : (r' : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 2 := pow_le_pow_left₀ r'.coe_nonneg hleρ 2
      constructor <;> linarith
    · -- An old point contradicts ghost-row separation.
      rw [kernelProbability_old] at hcost
      have hsepb := hsep _ c hbc z (by
        change (c : ℝ) - ((p.2 : ℝ) - ((r' ^ 2 : ℝ≥0) : ℝ)) ≤ 2 * (r₀ : ℝ) ^ 2
        have hsq : (r' : ℝ) ^ 2 ≤ (r₀ : ℝ) ^ 2 := pow_le_pow_left₀ r'.coe_nonneg hle₀ 2
        simp only [NNReal.coe_pow]
        linarith)
      have hlt := (ProbabilityMeasure.wassersteinOnePrimal_map_eq_of_complete_source _ _
        (isometry_old (hdiam _))).symm.trans_lt hcost
      exact absurd ((hsepb.trans_lt hlt).trans_le (by exact_mod_cast hle₀)) (lt_irrefl _)

/-- **The ghost line `{a_t}` is a dimension-0 regular chart over all of `I`** (Def 9.11 (2)–(5);
Thm 9.12, Claim 9.12.1, TeX l.4969–4990, l.5076–5080; plan S-GS): (3) as for `onePointChart`,
(4) since heat flows are constant along the ghost line, (5) with density `0`, since conjugate heat
flows give the ghost line no mass. -/
def ghostChart (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (hsep : ∃ r : ℝ≥0, 0 < r ∧ GhostRowSeparated G m r) :
    (ghostExtension G m D hdiam).RegularChart where
  dim := onePointChart.dim
  Carrier := onePointChart.Carrier
  times := I
  ordConnected_times := hI
  times_subset := subset_rfl
  metric := onePointChart.metric
  isRicciFlowOn := onePointChart.isRicciFlowOn.mono (subset_univ _)
  slice t _ := ghostPoint G m D hdiam ⟨t, t.2⟩
  isOpenEmbedding := isOpenEmbedding_ghostLine G m D hdiam hI hIl hsep
  localIsometry _ p := ⟨univ, univ_mem, fun a _ b _ => by
    have : Subsingleton onePointChart.Carrier :=
      inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
    rw [Subsingleton.elim a b, DifferentialGeometry.riemannianEDistOf_self]
    exact edist_self _⟩
  heat J hJ hJc hJl u _ v hv c hc d hd hcd := by
    refine @SmoothConvergence.Lemma923Map.Examples.isHeatOn_of_eq_const_of_fin_zero _ _
      onePointChart.chartedSpace onePointChart.isManifold _ _ _ hcd _
      (u.value ⟨c, hc⟩ (ghostPoint G m D hdiam ⟨c, hJ hc⟩)) fun t ht y => ?_
    rw [hv t (hJc.out hc hd ht) y]
    exact heatFlow_value_ghost_eq G m D hdiam hJ hJl u _ _
  conjugate J hJ _ hJr μ := by
    let : MeasurableSpace onePointChart.Carrier :=
      RicciFlow.Analysis.Heat.SmoothKernel.borelOf _
    have : Subsingleton onePointChart.Carrier :=
      inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0)))
    refine ⟨fun _ _ => 0, fun _ _ _ => le_rfl, fun t ht => Measure.ext fun A hA => ?_,
      fun c _ d _ _ => FlowBoxHeatExamples.isConjugateHeatOn_zero _ c d⟩
    refine (Measure.comap_apply _ (Function.injective_of_subsingleton _)
      (fun B _ => (Set.subsingleton_of_subsingleton.image
        (β := ((ghostExtension G m D hdiam).restrict hJ).Slice ⟨t, ht⟩) _).measurableSet) _
        hA).trans ((measure_mono_null ?_ (conjugateHeatFlow_ghost_eq_zero G m D hdiam hJ hJr μ
          ⟨t, ht⟩)).trans (by simp))
    rintro _ ⟨a, -, rfl⟩
    rfl

end Chart

end Bamler.MetricFlow

end
