/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairTimewiseLimitFixed
/-!
# Time continuity of a restricted limit flow and the source form of the uniformity clause

Journal Theorem 7.7 (Inventiones 2023, p. 1225; arXiv label `Thm_compactness_CF_conv_timewise`)
asserts uniform convergence over every compact `J ⊆ I^∞` for which the RESTRICTED limit flow
`𝒳^∞_J` is continuous (journal Definition 4.7 applied to the flow over the times `J`). The
fixed-interval headline `Bamler.MetricFlowPair.exists_timewise_limit_of_full_bounds` states the
test-set condition as continuity of the limit mean `D` on `J`. This module identifies the two.

For an actual pair `Q` with finite distinguished variances and ANY `J ⊆ Q.times`:

* if `Q.flow.restrict hJ` is time continuous, the actual mean restricted to `J` is continuous
  (`continuous_meanDistance_of_restrict_isTimeContinuous`); the witness is the restricted
  distinguished conjugate flow, so only finite variances are used;
* conversely, if `Q` is moreover H-concentrated, continuity of the restricted mean makes the
  restricted flow time continuous (`restrict_isTimeContinuous_iff`). This is journal
  Theorem 4.9 for the RESTRICTED flow: H-concentration restricts, and the restricted
  distinguished flow is a conjugate heat flow of the restricted flow with full support at every
  time of `J` (full support is a slice-wise condition), so it is a valid 4.9 witness;
* for a prescribed mean `D` on the ambient set this is continuity of `D` on `J`
  (`restrict_isTimeContinuous_iff_continuousOn`).

No compactness of `J` is needed. Finite test sets are automatic: every restriction to a finite
time set is time continuous (`isTimeContinuous_restrict_of_finite`).

The source-literal corollary `exists_timewise_limit_of_full_bounds_restrict` restates the
fixed-interval headline with the printed test-set condition: ONE complete separable
correspondence, constructed before every test set, realizes convergence retaining EVERY compact
`J ⊆ Q.times` for which `Q.flow.restrict hJ` is time continuous. In particular (`J = {t}`) it is
time-wise at every time, and continuity of the restricted flow is equivalent to continuity of
`D` on `J`.

Provenance. The direction "restricted flow continuous ⇒ mean continuous on `J`" and the
source-literal derivation from the headline were first proved by the independent reviewer R-E in
its audit probe
`project notes
REDeltaAudit.lean` (declarations `REDelta.continuous_meanDistance_of_restrict_isTimeContinuous`,
`REDelta.continuousOn_of_restrict_isTimeContinuous`, `REDelta.source_literal`); they are promoted
here with that provenance. The converse direction, the finite-set lemma and the equivalence form
of the corollary are new here.

Scope. Fixed finite-volume interval bounded above, as in the headline. Varying intervals,
unbounded past and uniqueness are treated elsewhere (uniqueness: `PairTimewiseUniqueness`).
-/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
open MetricFlow
universe u
variable {I J : Set ℝ}

/-- Journal Definition 4.7 for a restricted flow, tested by the restricted distinguished flow: if
the restriction of the actual flow of `Q` to `J ⊆ Q.times` is time continuous, the actual mean
distance of `Q` along `J` is continuous. Only finite distinguished variances are used.
(Promoted from R-E's audit probe `REDeltaAudit.lean`.) -/
theorem continuous_meanDistance_of_restrict_isTimeContinuous (Q : MetricFlowPair.{u} I)
    (hJ : J ⊆ Q.times) (hfin : ∀ t, Q.conjugate.variance t ≠ ∞)
    (hcont : (Q.flow.restrict hJ).IsTimeContinuous) :
    Continuous (fun t : J => Q.conjugate.meanDistance ⟨t, hJ t.2⟩) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact hcont t J subset_rfl t.2
    ((Q.conjugate.restrict Q.flow hJ).restrict (Q.flow.restrict hJ) subset_rfl)
    (fun s => hfin ⟨s, hJ s.2⟩)

/-- Journal Theorem 4.9 for the restriction of an actual H-concentrated pair with finite
variances to ANY time set `J ⊆ Q.times`: the restricted flow is time continuous exactly when the
actual mean distance along `J` is continuous. The restricted distinguished flow is a full-support
conjugate heat flow of the restricted flow and serves as the 4.9 witness. -/
theorem restrict_isTimeContinuous_iff (Q : MetricFlowPair.{u} I) {H : NNReal}
    (hH : Q.flow.IsHConcentrated H) (hfin : ∀ t, Q.conjugate.variance t ≠ ∞)
    (hJ : J ⊆ Q.times) :
    (Q.flow.restrict hJ).IsTimeContinuous ↔
      Continuous (fun t : J => Q.conjugate.meanDistance ⟨t, hJ t.2⟩) := by
  refine ⟨continuous_meanDistance_of_restrict_isTimeContinuous Q hJ hfin, fun hc t => ?_⟩
  exact (Q.flow.restrict hJ).isTimeContinuousAt_of_fullSupport_conjugateHeatFlow
    (hH.restrict Q.flow hJ) (Q.conjugate.restrict Q.flow hJ) t (fun s => hfin ⟨s, hJ s.2⟩)
    (Q.fullSupport ⟨t, hJ t.2⟩) hc.continuousAt

/-- Continuity of a function on the ambient set along `J` is continuity of its restriction to the
subtype of `J`, for `J` inside the ambient set. -/
theorem continuousOn_setOf_coe_mem_iff {α : Type*} [TopologicalSpace α] (D : I → α)
    (hJI : J ⊆ I) :
    ContinuousOn D {t : I | (t : ℝ) ∈ J} ↔
      Continuous (fun t : J => D ⟨t, hJI t.2⟩) := by
  let e : {t : I | (t : ℝ) ∈ J} ≃ₜ J :=
    { toFun := fun t => ⟨t.1.1, t.2⟩
      invFun := fun t => ⟨⟨t, hJI t.2⟩, t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  rw [continuousOn_iff_continuous_domRestrict]
  exact (e.symm.comp_continuous_iff' (f := {t : I | (t : ℝ) ∈ J}.domRestrict D)).symm

/-- The direction used by the source, stated for a mean function `D` on the ambient set: time
continuity of the restricted flow implies continuity of `D` along `J`. Only finite variances are
used. (Promoted from R-E's audit probe `REDeltaAudit.lean`.) -/
theorem continuousOn_of_restrict_isTimeContinuous (Q : MetricFlowPair.{u} I)
    (hJ : J ⊆ Q.times) (hfin : ∀ t, Q.conjugate.variance t ≠ ∞) (D : I → ℝ)
    (hm : ∀ t, Q.conjugate.meanDistance t = D ⟨t, Q.subset t.2⟩)
    (hcont : (Q.flow.restrict hJ).IsTimeContinuous) :
    ContinuousOn D {t : I | (t : ℝ) ∈ J} := by
  rw [continuousOn_setOf_coe_mem_iff D (hJ.trans Q.subset)]
  simpa only [hm] using continuous_meanDistance_of_restrict_isTimeContinuous Q hJ hfin hcont

/-- Journal Theorem 4.9 for the restriction of an actual H-concentrated pair with finite
variances and prescribed mean `D` to ANY `J ⊆ Q.times`: the restricted flow is time continuous
exactly when `D` is continuous along `J`. -/
theorem restrict_isTimeContinuous_iff_continuousOn (Q : MetricFlowPair.{u} I) {H : NNReal}
    (hH : Q.flow.IsHConcentrated H) (hfin : ∀ t, Q.conjugate.variance t ≠ ∞)
    (hJ : J ⊆ Q.times) (D : I → ℝ)
    (hm : ∀ t, Q.conjugate.meanDistance t = D ⟨t, Q.subset t.2⟩) :
    (Q.flow.restrict hJ).IsTimeContinuous ↔ ContinuousOn D {t : I | (t : ℝ) ∈ J} := by
  rw [Q.restrict_isTimeContinuous_iff hH hfin hJ,
    continuousOn_setOf_coe_mem_iff D (hJ.trans Q.subset)]
  simp only [hm]

end Bamler.MetricFlowPair

namespace Bamler.MetricFlow
universe u
variable {I J : Set ℝ}

/-- Every restriction of a metric flow to a finite set of times is time continuous: on a finite
time set every tested mean is continuous at every time, since finite subsets of `ℝ` are
discrete. No concentration, support or variance assumption is needed. -/
theorem isTimeContinuous_restrict_of_finite (F : MetricFlow.{u} I) (hJ : J ⊆ I)
    (hfin : J.Finite) : (F.restrict hJ).IsTimeContinuous := by
  intro t₀ K hKJ h₀ μ _
  have : DiscreteTopology K := (hfin.subset hKJ).instDiscreteTopology
  exact continuous_of_discreteTopology.continuousAt

end Bamler.MetricFlow

namespace Bamler.MetricFlowPair
open MetricFlow
universe u

/-- **Journal Theorem 7.7 on a fixed finite interval, source-literal uniformity clause.** Under the
hypotheses of the fixed-interval headline there are ONE strict subsequence, the pointwise limit
`D` of the original means, an actual limit pair `Q` defined at every time with the exact
Definition 7.1 bounds and mean exactly `D`, and ONE complete separable correspondence, chosen
before every test set, which realizes Definition 6.1 convergence retaining EVERY compact
`J ⊆ Q.times` for which the RESTRICTED limit flow `Q.flow.restrict hJ` is time continuous
(journal Definition 4.7). That condition is equivalent to continuity of `D` along `J`; in
particular it holds for every finite `J`, so the convergence is time-wise at every time and
(`J = ∅`) normal. -/
theorem exists_timewise_limit_of_full_bounds_restrict
    {I S : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hI : OrdConnected I) (hbounded : BddAbove I) (hvol : volume I ≠ ∞)
    (hS : S.Countable) (hSI : S ⊆ I) (hr : 0 < r)
    (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a)
    (P : ℕ → MetricFlowPair.{u} I) (hP : ∀ n, (P n).CompactnessBounds I H V b r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : I → ℝ,
      (∀ t : I, Tendsto (fun n => (P (φ n)).conjugate.meanDistance
        ⟨t, (hP (φ n)).fully t.2⟩) atTop (𝓝 (D t))) ∧
      ∃ Q : MetricFlowPair.{u} I, Q.times = I ∧ Q.CompactnessBounds I H V b r ∧
        (∀ t, Q.conjugate.meanDistance t = D ⟨t, Q.subset t.2⟩) ∧
        (∀ J : Set ℝ, ∀ hJ : J ⊆ Q.times,
          (Q.flow.restrict hJ).IsTimeContinuous ↔ ContinuousOn D {t : I | (t : ℝ) ∈ J}) ∧
        ∃ C : MetricFlow.Correspondence.{u, u}
          (fun o => (sequenceFamily (P ∘ φ) Q o).flow) I,
          (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
          (∀ n, C.times (some n) = (P (φ n)).times) ∧ C.times none = I ∧
          ∀ J : Set ℝ, IsCompact J → ∀ hJ : J ⊆ Q.times,
            (Q.flow.restrict hJ).IsTimeContinuous →
            ConvergesWithin (sequenceFamily (P ∘ φ) Q) C J := by
  obtain ⟨φ, hφ, D, hlim, -, -, -, -, -, -, -, -, -, Q, hQ, hQb, hQv, hQm, -, C, hCc, hCs, hCt,
      hCn, hconv⟩ :=
    exists_timewise_limit_of_full_bounds hI hbounded hvol hS hSI hr hb P hP
  have hfin (t : Q.times) : Q.conjugate.variance t ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hQv t)
  have hiff (J : Set ℝ) (hJ : J ⊆ Q.times) :
      (Q.flow.restrict hJ).IsTimeContinuous ↔ ContinuousOn D {t : I | (t : ℝ) ∈ J} :=
    Q.restrict_isTimeContinuous_iff_continuousOn hQb.concentrated hfin hJ D hQm
  exact ⟨φ, hφ, D, hlim, Q, hQ, hQb, hQm, hiff, C, hCc, hCs, hCt, hCn,
    fun J hJc hJ hcont => hconv J hJc (hJ.trans Q.subset) ((hiff J hJ).mp hcont)⟩

end Bamler.MetricFlowPair
