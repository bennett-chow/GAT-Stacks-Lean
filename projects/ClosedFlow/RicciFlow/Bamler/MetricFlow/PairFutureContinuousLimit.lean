/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairTimewiseLimitFixed
import RicciFlow.Bamler.MetricFlow.FutureCompletionOldContinuity
import RicciFlow.Bamler.MetricFlow.PairTimewiseUniqueness
import RicciFlow.Bamler.MetricFlow.PairControlledIsometry
/-!
# The future-continuous limit on a fixed interval (corrected journal Theorem 7.6, existence)

Journal Theorem 7.6 (Inventiones 2023, p. 1225; arXiv label `Thm_compactness_CF_conv_fut_cont`,
statement at lines 4237-4250 of the pinned TeX, proof at lines 4694-4697) asserts: after passing
to a subsequence there is, up to isometry, a unique flow pair in `F_{I^∞}(H, V, b, r)` whose flow
is future continuous, together with one correspondence realizing convergence on compact
time-intervals (normal convergence if `I^∞` is finite); the convergence is time-wise at any time
at which `X^∞` is continuous, and uniform over any compact `J` containing only such times.

Two printed claims are false. Both were proved in Lean by the producer P-D and re-derived
independently by the reviewer R-D
(the project notes,
section B and "Minimal corrected 7.6 contract"):

1. uniqueness fails at a discontinuous `t_max ∈ I^∞` (a doubled top slice);
2. the time-wise clause cannot hold at a least time `min I^∞` where the limiting mean jumps:
   by journal Definition 4.7 a future-continuous flow is "continuous" there, but time-wise
   convergence would force the jumped value.

This module proves the EXISTENCE half of R-D's corrected contract on one fixed interval `I`
(finite volume, bounded above), for original pairs fully defined on `I` with the exact
Definition 7.1 bounds (`exists_futureContinuous_limit_of_full_bounds`):

* the limit `R` is fully defined over `I`, future continuous at EVERY time, and lies in the
  controlled class `F^J_I(H, V, b, r)` for EVERY `J ⊆ I`, in particular the printed
  `F_I(H, V, b, r) = F^∅_I`, the class `F^{I ∩ {sSup I}}_I` and the full class `F^I_I`;
* its mean is the pointwise limit `D` of the original means at every time where `D` is
  continuous and at an attained supremum; at every time having an earlier time of `I`, `R` is
  time continuous exactly where `D` is continuous;
* ONE complete separable correspondence realizes normal convergence, time-wise convergence at
  every time where `D` is continuous and at an attained supremum (and so at every time where
  `R` is time continuous, except a least time where `D` jumps), and convergence retaining every
  compact `J` consisting of such times on which `D` is continuous.

Difference from the printed statement: the time-wise and uniformity clauses are indexed by the
continuity times of the limiting MEAN `D` together with `t_max ∈ I`, not by the continuity
times of `X^∞`. The two indexings agree except at a least time where `D` jumps (excluded here,
error 2) and at `t_max` (added here; this is what restores uniqueness, error 1). The continuity
of `D` on a compact test set `J` matters only when `J` accumulates from the left at an attained
supremum where `D` jumps; uniform convergence over such `J` is false. Uniqueness over the whole
interval is proved in `PairFutureContinuousUniqueness`.

Route. The fixed-interval Theorem 7.7 core `exists_timewise_limit_of_full_bounds` (producer P-E)
gives the subsequence, `D`, an actual limit `Q` with mean `D` at every time and the
correspondence `C`. The representative
`exists_futureContinuous_representative_of_continuity_times` (producer P-D) completes the
restriction of `Q` to the continuity times of `D` and the attained supremum; it gives `R` and a
probability- and kernel-preserving almost-always isometry `e : Q → R` defined at every such
time. The correspondence is transported along `e` (`transportLimit`): the limit slot is replaced,
its embedding times are intersected with the isometry domain and its embeddings are composed
with the inverse slice isometries. Comparisons retaining a set on which `e` is defined
transport with unchanged radius (`transportLimitComparison`), discarding the null set of missing
isometry times. The countably many discontinuity times of `D` (other than the top) are missing
from the isometry domain; they enter only as exceptional times.

`transportLimit` and `transportLimitComparison` generalize
`Bamler.MetricFlowPair.BinaryCorrespondence.transportLeft` and
`Bamler.MetricFlowPair.BinaryCorrespondence.transportLeftComparison` from the first slot of a
binary correspondence to the limit slot of an `Option ℕ`-indexed family (`withLimit`). They
complement `Bamler.MetricFlowPair.AEIsometry.fDistance_eq_right`, which transports intrinsic
distances. That route (used in `PairAllTimeLimit`) rebuilds a correspondence only for countably
many increasing test sets, whereas here one correspondence must serve uncountably many test sets.
-/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
open MeasureTheory.ProbabilityMeasure
namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
universe u v

variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {R : MetricFlowPair.{u} (I none)}

/-- Replace the limit slot of an `Option ℕ`-indexed correspondence along an actual almost-always
pair isometry `e : (P none).AEIsometry R`. The limit embedding times are intersected with the
isometry domain and the limit embeddings are composed with the inverse slice isometries; the
ambient slices and all source embeddings are unchanged. This generalizes
`BinaryCorrespondence.transportLeft` from binary correspondences to the limit slot. -/
noncomputable def transportLimit (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    (e : (P none).AEIsometry R) :
    MetricFlow.Correspondence.{u, v} (fun o => (withLimit P R o).flow) A where
  Space := C.Space
  metric := C.metric
  times
    | some n => C.times (some n)
    | none => C.times none ∩ e.times
  subset_domain
    | some n => C.subset_domain (some n)
    | none => fun _ ht => e.subset_right ht.2
  subset_ambient
    | some n => C.subset_ambient (some n)
    | none => inter_subset_left.trans (C.subset_ambient none)
  embedding
    | some n => C.embedding (some n)
    | none => fun t => C.embedding none ⟨t, t.2.1⟩ ∘ (e.iso.slice ⟨t, t.2.2⟩).symm
  isometry_embedding
    | some n => C.isometry_embedding (some n)
    | none => fun t =>
      (C.isometry_embedding none ⟨t, t.2.1⟩).comp (e.iso.slice ⟨t, t.2.2⟩).symm.isometry

/-- Every source embedding domain is retained exactly. -/
@[simp] theorem transportLimit_times_some
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    (e : (P none).AEIsometry R) (n : ℕ) :
    (transportLimit C e).times (some n) = C.times (some n) := rfl

/-- The limit embedding domain is the original one intersected with the isometry domain. -/
@[simp] theorem transportLimit_times_none
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    (e : (P none).AEIsometry R) :
    (transportLimit C e).times none = C.times none ∩ e.times := rfl

/-- For every ordered pair of common times, transporting the limit terminal point by the actual
slice isometry preserves the exact backward kernel comparison cost. -/
theorem transportLimit_kernelTransportCost
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    (e : (P none).AEIsometry R) (n : ℕ)
    (s t : (transportLimit C e).commonTimes (some n) none) (hst : s ≤ t)
    (x : (P (some n)).flow.Slice ⟨t, C.subset_domain (some n) t.2.1⟩)
    (y : (P none).flow.Slice ⟨t, e.subset_left t.2.2.2⟩) :
    (transportLimit C e).kernelTransportCost (some n) none s t hst
      (x, e.iso.slice ⟨t, t.2.2.2⟩ y) =
      C.kernelTransportCost (some n) none ⟨s, s.2.1, s.2.2.1⟩ ⟨t, t.2.1, t.2.2.1⟩ hst (x, y) := by
  let a : e.times := ⟨s, s.2.2.2⟩
  let b : e.times := ⟨t, t.2.2.2⟩
  let f := C.embedding none ⟨s, s.2.2.1⟩
  let g := f ∘ (e.iso.slice a).symm
  have hg : Measurable g := (C.measurable_embedding none _).comp
    (e.iso.slice a).symm.continuous.measurable
  have hk := e.iso.map_kernel a b hst y
  have he : g ∘ (e.iso.slice a) = f := by
    funext z
    exact congrArg f ((e.iso.slice a).symm_apply_apply z)
  have hrow : (R.flow.kernelProbability ⟨s, e.subset_right a.2⟩
      ⟨t, e.subset_right b.2⟩ hst (e.iso.slice b y)).map g =
      ((P none).flow.kernelProbability ⟨s, e.subset_left a.2⟩
        ⟨t, e.subset_left b.2⟩ hst y).map f := by
    apply Subtype.ext
    calc
      _ = (((P none).flow.kernel ⟨s, e.subset_left a.2⟩
          ⟨t, e.subset_left b.2⟩ hst y).map (e.iso.slice a)).map g :=
        congrArg (fun m => m.map g) hk.symm
      _ = ((P none).flow.kernel ⟨s, e.subset_left a.2⟩
          ⟨t, e.subset_left b.2⟩ hst y).map (g ∘ (e.iso.slice a)) :=
        Measure.map_map hg (e.iso.slice a).continuous.measurable
      _ = _ := congrArg (fun k => ((P none).flow.kernel ⟨s, e.subset_left a.2⟩
        ⟨t, e.subset_left b.2⟩ hst y).map k) he
  exact congrArg₂ wassersteinOnePrimal rfl hrow

/-- Transport an actual comparison of the slots `some n` and `none` along `e`, when `e` is
defined at every retained time. The exceptional set is the original one together with the null
set of ambient limit times missing from the isometry domain; the radius is unchanged, and each
coupling is pushed through the identity on the source slice and the actual limit slice isometry.
This generalizes `BinaryCorrespondence.transportLeftComparison`. -/
noncomputable def transportLimitComparison
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    (e : (P none).AEIsometry R) (n : ℕ) {r : ℝ} (hJ : e.IsFullyDefinedOn J)
    (B : C.AdmissibleComparison (some n) none (P (some n)).conjugate (P none).conjugate J r) :
    (transportLimit C e).AdmissibleComparison (some n) none
      (withLimit P R (some n)).conjugate (withLimit P R none).conjugate J r := by
  let N : Set ℝ := A ∩ (I none \ e.times)
  have hN : volume N = 0 := measure_mono_null inter_subset_right e.null_ambient_left
  have hJN : Disjoint J N := Set.disjoint_left.mpr fun _ ht hn => hn.2.2 (hJ ht)
  let B₀ := B.discardNullTimes hN inter_subset_left hJN
  let T : Set ℝ := A \ B₀.exceptional
  have hg : T ⊆ e.times := by
    intro t ht
    by_contra h
    have hI : t ∈ I none := (P none).subset (C.subset_domain none (B₀.defined ht).2)
    exact ht.2 (Or.inr ⟨ht.1, hI, h⟩)
  have hd : T ⊆ (transportLimit C e).commonTimes (some n) none :=
    fun t ht => ⟨(B₀.defined ht).1, (B₀.defined ht).2, hg ht⟩
  let f (t : T) :
      (P (some n)).flow.Slice ⟨t, C.subset_domain (some n) (B₀.defined t.2).1⟩ ×
        (P none).flow.Slice ⟨t, e.subset_left (hg t.2)⟩ →
      (P (some n)).flow.Slice ⟨t, C.subset_domain (some n) (B₀.defined t.2).1⟩ ×
        R.flow.Slice ⟨t, e.subset_right (hg t.2)⟩ :=
    Prod.map id (e.iso.slice ⟨t, hg t.2⟩)
  have hf (t : T) : Measurable (f t) :=
    measurable_id.prodMap (e.iso.slice ⟨t, hg t.2⟩).continuous.measurable
  refine {
    positive := B₀.positive
    exceptional := B₀.exceptional
    measurable_exceptional := B₀.measurable_exceptional
    exceptional_subset := B₀.exceptional_subset
    retained := B₀.retained
    defined := hd
    coupling := fun t => (B₀.coupling t).map (f t)
    isCoupling := ?_
    volume_le := B₀.volume_le
    kernel_cost_le := ?_ }
  · intro t
    have h := (B₀.isCoupling t).map measurable_id
      (e.iso.slice ⟨t, hg t.2⟩).continuous.measurable
    exact ⟨h.fst_eq.trans Measure.map_id, h.snd_eq.trans (e.map_probability ⟨t, hg t.2⟩)⟩
  · intro s t hst
    let s' : (transportLimit C e).commonTimes (some n) none := ⟨s, hd s.2⟩
    let t' : (transportLimit C e).commonTimes (some n) none := ⟨t, hd t.2⟩
    calc
      _ = ∫⁻ p, (transportLimit C e).kernelTransportCost (some n) none s' t' hst (f t p)
          ∂B₀.coupling t :=
        lintegral_map ((transportLimit C e).measurable_kernelTransportCost (some n) none s' t'
          hst) (hf t)
      _ = ∫⁻ p, C.kernelTransportCost (some n) none (B₀.commonTime s) (B₀.commonTime t) hst p
          ∂B₀.coupling t :=
        lintegral_congr (fun p => transportLimit_kernelTransportCost C e n s' t' hst p.1 p.2)
      _ ≤ _ := B₀.kernel_cost_le s t hst

/-- Transport along `e` does not increase the within-distance of the slots `some n` and `none`
retaining any set on which `e` is defined. -/
theorem fDistanceWithin_transportLimit_le
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    (e : (P none).AEIsometry R) (n : ℕ) (hJ : e.IsFullyDefinedOn J) :
    fDistanceWithin (withLimit P R) (transportLimit C e) (some n) none J ≤
      fDistanceWithin P C (some n) none J :=
  MetricFlow.Correspondence.le_fDistanceWithin fun _ B =>
    MetricFlow.Correspondence.fDistanceWithin_le_of_comparison
      (transportLimitComparison C e n hJ B)

/-- Journal Definition 6.1 convergence retaining a set on which `e` is defined transports to the
new limit, in the transported correspondence. -/
theorem ConvergesWithin.transportLimit
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    (h : ConvergesWithin P C J) (e : (P none).AEIsometry R) (hJ : e.IsFullyDefinedOn J) :
    ConvergesWithin (withLimit P R) (transportLimit C e) J := by
  rw [convergesWithin_iff] at h ⊢
  refine ⟨h.1, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.2 (fun _ => bot_le)
    (fun n => fDistanceWithin_transportLimit_le C e n hJ)⟩

end Bamler.MetricFlowPair

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
universe u

/-- Exact Definition 7.1 bounds retaining `J` give those retaining any `J' ⊆ J`: when the top is
dropped from the retained set, the left-limit variance bound follows from the propagated past
variance bound of either alternative. -/
theorem CompactnessBounds.mono {I J J' : Set ℝ} {P : MetricFlowPair.{u} I} {H V : NNReal}
    {b : ℝ → ℝ} {r : ℝ} (h : P.CompactnessBounds J H V b r) (hI : OrdConnected I)
    (hbounded : BddAbove I) (hJ' : J' ⊆ J) : P.CompactnessBounds J' H V b r where
  fully := hJ'.trans h.fully
  concentrated := h.concentrated
  terminal hT := h.terminal (hJ' hT)
  left_limit _ := P.conjugate.leftVarianceLimsup_le_of_variance_bound (H := H)
    fun t ht => h.variance_le_of_lt hI hbounded t ht

/-- **Corrected journal Theorem 7.6 on a fixed interval: existence.** Let `I` be an interval
bounded above with finite volume, and let the ORIGINAL pairs `P n` be fully defined on `I` with
the exact Definition 7.1 bounds. After passing to ONE subsequence, with `D` the pointwise limit
of the original means (countably many discontinuities), there is an actual limit pair `R`:

* fully defined on `I`, future continuous at EVERY time, in `F^J_I(H, V, b, r)` for EVERY
  `J ⊆ I` (including the printed `J = ∅`);
* with mean `D` at every time where `D` is continuous and at an attained supremum, and time
  continuous, at every time having an earlier time, exactly where `D` is continuous;

and ONE complete separable correspondence of the original subsequence and `R`, embedding every
original actual domain and every retained time, in which the convergence is normal, time-wise at
every time where `D` is continuous and at an attained supremum (hence at every time where `R` is
time continuous, unless it is a least time where `D` jumps), and uniform over every compact
`J ⊆ I` of such times on which `D` is continuous.

This is R-D's corrected contract (the project notes). It differs from the printed
statement by indexing the time-wise and uniformity clauses by continuity of `D` and the attained
supremum instead of continuity of `X^∞`; at a least time where `D` jumps the printed clause is
false. -/
theorem exists_futureContinuous_limit_of_full_bounds
    {I : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hI : OrdConnected I) (hbounded : BddAbove I) (hvol : volume I ≠ ∞) (hr : 0 < r)
    (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a)
    (P : ℕ → MetricFlowPair.{u} I) (hP : ∀ n, (P n).CompactnessBounds I H V b r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : I → ℝ,
      (∀ t : I, Tendsto (fun n => (P (φ n)).conjugate.meanDistance
        ⟨t, (hP (φ n)).fully t.2⟩) atTop (𝓝 (D t))) ∧
      {t | ¬ ContinuousAt D t}.Countable ∧
      ∃ R : MetricFlowPair.{u} I, R.times = I ∧ R.flow.IsFutureContinuous ∧
        (∀ J ⊆ I, R.CompactnessBounds J H V b r) ∧
        (∀ t : R.times, (ContinuousAt D ⟨t, R.subset t.2⟩ ∨ (t : ℝ) = sSup I) →
          R.conjugate.meanDistance t = D ⟨t, R.subset t.2⟩) ∧
        (∀ t : R.times, (∃ s ∈ I, s < (t : ℝ)) →
          (R.flow.IsTimeContinuousAt t ↔ ContinuousAt D ⟨t, R.subset t.2⟩)) ∧
        ∃ C : MetricFlow.Correspondence.{u, u}
            (fun o => (sequenceFamily (P ∘ φ) R o).flow) I,
          (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
          (∀ n, C.times (some n) = (P (φ n)).times) ∧
          (∀ t : I, (ContinuousAt D t ∨ (t : ℝ) = sSup I) → (t : ℝ) ∈ C.times none) ∧
          ConvergesWithin (sequenceFamily (P ∘ φ) R) C ∅ ∧
          (∀ t : I, (ContinuousAt D t ∨ (t : ℝ) = sSup I) →
            ConvergesWithin (sequenceFamily (P ∘ φ) R) C {(t : ℝ)}) ∧
          (∀ t : R.times, R.flow.IsTimeContinuousAt t →
            ((∃ s ∈ I, s < (t : ℝ)) ∨ ContinuousAt D ⟨t, R.subset t.2⟩) →
            ConvergesWithin (sequenceFamily (P ∘ φ) R) C {(t : ℝ)}) ∧
          ∀ J : Set ℝ, IsCompact J → J ⊆ I →
            (∀ t : I, (t : ℝ) ∈ J → ContinuousAt D t ∨ (t : ℝ) = sSup I) →
            ContinuousOn D {t | (t : ℝ) ∈ J} →
            ConvergesWithin (sequenceFamily (P ∘ φ) R) C J := by
  obtain ⟨φ, hφ, D, hlim, -, -, hDc, -, -, -, -, -, -, Q, hQ, hQb, hQv, hQm, -, C, hCc, hCs,
      hCt, hCn, hconv⟩ :=
    exists_timewise_limit_of_full_bounds hI hbounded hvol countable_empty (empty_subset I) hr hb
      P hP
  have hfin (t : Q.times) : Q.conjugate.variance t ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hQv t)
  obtain ⟨R, hR, hRH, -, hRfc, hRm, hRc, -, e, he⟩ :=
    exists_futureContinuous_representative_of_continuity_times Q hQb.concentrated hI hbounded hQ
      hfin D hQm
  -- the retained times: continuity times of `D` and the attained supremum
  have hgood (t : I) (ht : ContinuousAt D t ∨ (t : ℝ) = sSup I) : (t : ℝ) ∈ e.times :=
    he (ht.elim (fun h => Or.inl ⟨t.2, h⟩) fun h => Or.inr ⟨t.2, h⟩)
  -- the controlled bounds of the representative
  have hR₀ : R.CompactnessBounds (I ∩ {sSup I}) H V b r :=
    (hQb.mono hI hbounded inter_subset_left).of_concentrated_aeIsometry hI hbounded e
      (fun t ht => he (Or.inr ht)) hRH
  have hRb (J : Set ℝ) (hJI : J ⊆ I) : R.CompactnessBounds J H V b r :=
    { fully := hJI.trans hR.symm.subset
      concentrated := hRH
      terminal := fun hT => hR₀.terminal ⟨hJI hT, rfl⟩
      left_limit := fun _ => R.conjugate.leftVarianceLimsup_le_of_variance_bound (H := H)
        fun t ht => hR₀.variance_le_of_lt hI hbounded t ht }
  have hRm' (t : R.times) (ht : ContinuousAt D ⟨t, R.subset t.2⟩ ∨ (t : ℝ) = sSup I) :
      R.conjugate.meanDistance t = D ⟨t, R.subset t.2⟩ :=
    hRm t (ht.imp_left fun h => ⟨R.subset t.2, h⟩)
  refine ⟨φ, hφ, D, hlim, hDc, R, hR, hRfc, hRb, hRm', hRc, ?_⟩
  -- transport the correspondence of `Q` to `R` along `e`
  rw [← withLimit_sequenceFamily (P ∘ φ) Q R]
  have htw (t : I) (ht : ContinuousAt D t ∨ (t : ℝ) = sSup I) :
      ConvergesWithin (withLimit (sequenceFamily (P ∘ φ) Q) R) (transportLimit C e)
        {(t : ℝ)} :=
    (hconv {(t : ℝ)} isCompact_singleton (singleton_subset_iff.mpr t.2)
      (Set.Subsingleton.continuousOn (s := {s : I | (s : ℝ) ∈ ({(t : ℝ)} : Set ℝ)})
        (fun _ hs _ ht => Subtype.ext (hs.trans ht.symm)) D)).transportLimit e
      (singleton_subset_iff.mpr (hgood t ht))
  refine ⟨transportLimit C e, hCc, hCs, hCt, fun t ht => ⟨by rw [hCn]; exact t.2, hgood t ht⟩,
    ?_, htw, fun t htc hor => ?_, fun J hJ hJI hgJ hDJ => ?_⟩
  · exact (hconv ∅ isCompact_empty (empty_subset I) (by simp)).transportLimit e
      (empty_subset _)
  · refine htw ⟨t, R.subset t.2⟩ (Or.inl ?_)
    rcases hor with h | h
    · exact (hRc t h).mp htc
    · exact h
  · exact (hconv J hJ hJI hDJ).transportLimit e fun t ht => hgood ⟨t, hJI ht⟩ (hgJ _ ht)

end Bamler.MetricFlowPair
