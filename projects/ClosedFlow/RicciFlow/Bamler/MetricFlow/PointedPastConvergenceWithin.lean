/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairConvergenceWithinWindows
import RicciFlow.Bamler.MetricFlow.PointedPastConvergenceLimit
/-! # Convergence of pairs of the past under whole-domain convergence
Journal Section 6.8, the argument before Theorem 6.24, for metric flow pairs over intervals
converging within a correspondence on the WHOLE limit domain (journal Definition 6.1), as in the
source. Whole-domain convergence need not put the compact intervals of the limit interval
eventually into the source intervals: the sources may miss a closed left endpoint of the limit
interval (main's endpoint finding, `TangentFlowLimitEndpointExample`). This is harmless for the
points: journal Theorem 6.19 holds under whole-domain convergence on every compact interval of
the closed hull `I none ∩ (-∞, t)` of the open past (`ConvergesWithin.exists_pointConvergesWithinIn`
in `PointRepresentation`). For the pairs of the past, journal Theorem 6.18 (ii) is applied to the
pairs restricted to the past with room `pastWithRoom (I none) t`, whose compact windows do lie
eventually in the source intervals (`PairConvergenceWithinWindows`). Point convergence moves
between the original and the restricted pairs in both directions:

* `pointConvergesWithinIn_of_restrictFamily` and its converse
  `pointConvergesWithinIn_restrictFamily`: convergence of points (journal Definition 6.10 on the
  compact intervals of a hull) of the restricted pairs, within the correspondence truncated to the
  restriction set, is convergence of the same points of the original pairs within the original
  correspondence, on the same hull inside the restriction set and with the same retained set `J`;
* `Correspondence.widen`: a correspondence of the flows restricted to smaller time sets is a
  correspondence of their restrictions to larger ones, with the same embeddings and comparisons;
* `Correspondence.PointConvergesWithinIn.mono`: point convergence passes to smaller hulls.

`ConvergesWithin.exists_tendsto_fDistance_pointedPast` is the whole-domain form of
`ConvergesWithinOnCompacts.exists_tendsto_fDistance_pointedPast`, with the same conclusion: the
points converge on the compact intervals of `I none ∩ (-∞, t)` (with the retained set `J`
unchanged), and the pairs of the past converge on every window `[a, t]` of the limit interval
with room `a' < a` in the limit interval.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
universe u v w
noncomputable section

namespace Bamler.MetricFlow.Correspondence

section Widen

variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {T U : ι → Set ℝ}
  (hTU : ∀ i, T i ⊆ U i) (hU : ∀ i, U i ⊆ I i) {B : Set ℝ}

/-- A correspondence of the restrictions of flows to time sets `T i` as a correspondence of their
restrictions to larger time sets `U i ⊇ T i`, with the same ambient slices, embedded times and
embeddings. -/
def widen (C : Correspondence.{u, v} (fun i => (F i).restrict ((hTU i).trans (hU i))) B) :
    Correspondence.{u, v} (fun i => (F i).restrict (hU i)) B where
  Space := C.Space
  metric := C.metric
  times := C.times
  subset_domain i := (C.subset_domain i).trans (hTU i)
  subset_ambient := C.subset_ambient
  embedding i t := C.embedding i t
  isometry_embedding i t := C.isometry_embedding i t

variable {hTU hU} {C : Correspondence.{u, v} (fun i => (F i).restrict ((hTU i).trans (hU i))) B}
  {i j : ι} {μ : ((F i).restrict ((hTU i).trans (hU i))).ConjugateHeatFlow}
  {ν : ((F j).restrict ((hTU j).trans (hU j))).ConjugateHeatFlow}
  {μ' : ((F i).restrict (hU i)).ConjugateHeatFlow} {ν' : ((F j).restrict (hU j)).ConjugateHeatFlow}
  {J : Set ℝ} {r : ℝ}

/-- An actual comparison in a correspondence of restricted flows is an actual comparison in its
widening, with the same exceptional set and couplings, between conjugate heat flows with the same
probabilities at the times of the smaller sets. -/
def AdmissibleComparison.widen
    (hμ : ∀ s (hs : s ∈ T i), μ'.probability ⟨s, hTU i hs⟩ = μ.probability ⟨s, hs⟩)
    (hν : ∀ s (hs : s ∈ T j), ν'.probability ⟨s, hTU j hs⟩ = ν.probability ⟨s, hs⟩)
    (D : C.AdmissibleComparison i j μ ν J r) :
    (C.widen hTU hU).AdmissibleComparison i j μ' ν' J r where
  positive := D.positive
  exceptional := D.exceptional
  measurable_exceptional := D.measurable_exceptional
  exceptional_subset := D.exceptional_subset
  retained := D.retained
  defined := D.defined
  coupling := D.coupling
  isCoupling t := by
    have hc := D.isCoupling t
    rw [← hμ _ (C.subset_domain i (D.defined t.2).1),
      ← hν _ (C.subset_domain j (D.defined t.2).2)] at hc
    exact hc
  volume_le := D.volume_le
  kernel_cost_le := D.kernel_cost_le

/-- Widening a correspondence of restricted flows cannot increase the within-distance of
conjugate heat flows with the same probabilities at the times of the smaller sets. -/
theorem fDistanceWithin_widen_le
    (hμ : ∀ s (hs : s ∈ T i), μ'.probability ⟨s, hTU i hs⟩ = μ.probability ⟨s, hs⟩)
    (hν : ∀ s (hs : s ∈ T j), ν'.probability ⟨s, hTU j hs⟩ = ν.probability ⟨s, hs⟩) :
    (C.widen hTU hU).fDistanceWithin i j μ' ν' J ≤ C.fDistanceWithin i j μ ν J :=
  le_fDistanceWithin fun _ D => fDistanceWithin_le_of_comparison (D.widen hμ hν)

end Widen

/-- Point convergence on the compact intervals of a hull (journal Definition 6.10) passes to every
smaller hull. -/
theorem PointConvergesWithinIn.mono {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)}
    {A J : Set ℝ} {C : Correspondence.{u, v} F A} {T : ∀ o, I o} {x : ∀ o, (F o).Slice (T o)}
    {K K' : Set ℝ} (h : C.PointConvergesWithinIn T x J K) (hK : K' ⊆ K) :
    C.PointConvergesWithinIn T x J K' :=
  ⟨h.1, h.2.mono hK⟩

end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence

variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- **Point convergence transports from the restricted pairs.** Convergence of points of the
pairs restricted to `W` (journal Definition 6.10 on the compact intervals of a hull `K ⊆ W`),
within the correspondence truncated to `W`, is convergence of the same points of the original
pairs within the original correspondence, on the same hull and with the same retained set. -/
theorem pointConvergesWithinIn_of_restrictFamily {W K : Set ℝ} (hKW : K ⊆ W) {t : ℝ}
    (ht : ∀ o, t ∈ (P o).times) (htW : t ∈ W) {xs : ∀ o, (P o).flow.Slice ⟨t, ht o⟩}
    (h : (restrictCorrespondence C W).PointConvergesWithinIn
      (fun o => (⟨t, ⟨(P o).subset (ht o), htW⟩, ht o⟩ : (restrictFamily P W o).times)) xs J K) :
    C.PointConvergesWithinIn (fun o => ⟨t, ht o⟩) xs J K := by
  replace h := (pointConvergesWithinIn_iff _ _ _ _ _).mp h
  refine (pointConvergesWithinIn_iff _ _ _ _ _).mpr ⟨h.1, fun a b hab => ?_⟩
  have habW : Icc a b ⊆ W := hab.trans hKW
  obtain ⟨h₁, h₂, E, hE, hgood, hvol, hW⟩ := h.2 a b hab
  refine ⟨fun s hs => ⟨(h₁ hs).1.2, (h₁ hs).2⟩, h₂.mono fun n hn s hs => ⟨(hn hs).1.2, (hn hs).2⟩,
    E, fun n => ⟨(hE n).1, fun s hs => ⟨((hE n).2 hs).1.1, ((hE n).2 hs).2⟩⟩,
    hgood.mono fun n hn => ⟨?_, ?_, ?_⟩, hvol, fun ε hε => (hW ε hε).mono fun n hn => ?_⟩
  · rintro s ⟨⟨hJ, hs⟩, hS, hst⟩
    obtain ⟨⟨⟨⟨-, hP⟩, hst'⟩, ⟨hA, -⟩, hs'⟩, hsE⟩ :=
      hn.1 ⟨⟨hJ, hs⟩, ⟨⟨(P none).subset hS, habW hs⟩, hS⟩, hst⟩
    exact ⟨⟨⟨hP, hst'⟩, hA, hs'⟩, hsE⟩
  · ext s
    constructor
    · rintro ⟨⟨⟨hS, hst⟩, hA, hs⟩, hsE⟩
      obtain ⟨⟨⟨⟨-, hP⟩, hst'⟩, ⟨hA', -⟩, hs'⟩, hsE'⟩ := (Set.ext_iff.mp hn.2.1 s).mp
        ⟨⟨⟨⟨⟨(P _).subset hS, habW hs⟩, hS⟩, hst⟩, ⟨hA, habW hs⟩, hs⟩, hsE⟩
      exact ⟨⟨⟨hP, hst'⟩, hA', hs'⟩, hsE'⟩
    · rintro ⟨⟨⟨hS, hst⟩, hA, hs⟩, hsE⟩
      obtain ⟨⟨⟨⟨-, hP⟩, hst'⟩, ⟨hA', -⟩, hs'⟩, hsE'⟩ := (Set.ext_iff.mp hn.2.1 s).mpr
        ⟨⟨⟨⟨⟨(P _).subset hS, habW hs⟩, hS⟩, hst⟩, ⟨hA, habW hs⟩, hs⟩, hsE⟩
      exact ⟨⟨⟨hP, hst'⟩, hA', hs'⟩, hsE'⟩
  · rintro s ⟨⟨⟨hS, hst⟩, hA, hs⟩, hsE⟩
    have hc := hn.2.2 ⟨⟨⟨⟨⟨(P none).subset hS, habW hs⟩, hS⟩, hst⟩, ⟨hA, habW hs⟩, hs⟩, hsE⟩
    exact ⟨⟨hc.1.1.1.1, hA, hs⟩, ⟨hc.2.1.1.1, hA, hs⟩⟩
  · intro s hs₁ hs₀ hc hsE
    have hsW : s ∈ W := habW hc.1.2.2
    refine hn s ⟨⟨⟨(P _).subset hs₁.1, hsW⟩, hs₁.1⟩, hs₁.2⟩
      ⟨⟨⟨(P none).subset hs₀.1, hsW⟩, hs₀.1⟩, hs₀.2⟩ ⟨⟨⟨⟨hc.1.1, ?_, ?_⟩, ?_⟩, ?_⟩,
        ⟨⟨⟨hc.2.1, ?_, ?_⟩, ?_⟩, ?_⟩⟩ hsE
    · exact ⟨(P _).subset (C.subset_domain _ hc.1.1), hsW⟩
    · exact C.subset_domain _ hc.1.1
    · exact ⟨hc.1.2.1, hsW⟩
    · exact ⟨⟨hc.1.2.1, hsW⟩, hc.1.2.2⟩
    · exact ⟨(P none).subset (C.subset_domain _ hc.2.1), hsW⟩
    · exact C.subset_domain _ hc.2.1
    · exact ⟨hc.1.2.1, hsW⟩
    · exact ⟨⟨hc.1.2.1, hsW⟩, hc.1.2.2⟩

/-- **Point convergence transports to the restricted pairs**, the converse of
`pointConvergesWithinIn_of_restrictFamily`. Convergence of points of the pairs within the
correspondence (journal Definition 6.10 on the compact intervals of a hull `K ⊆ W`) is
convergence of the same points of the pairs restricted to `W`, within the correspondence
truncated to `W`, on the same hull and with the same retained set. -/
theorem pointConvergesWithinIn_restrictFamily {W K : Set ℝ} (hKW : K ⊆ W) {t : ℝ}
    (ht : ∀ o, t ∈ (P o).times) (htW : t ∈ W) {xs : ∀ o, (P o).flow.Slice ⟨t, ht o⟩}
    (h : C.PointConvergesWithinIn (fun o => ⟨t, ht o⟩) xs J K) :
    (restrictCorrespondence C W).PointConvergesWithinIn
      (fun o => (⟨t, ⟨(P o).subset (ht o), htW⟩, ht o⟩ : (restrictFamily P W o).times)) xs
      J K := by
  replace h := (pointConvergesWithinIn_iff _ _ _ _ _).mp h
  refine (pointConvergesWithinIn_iff _ _ _ _ _).mpr ⟨h.1, fun a b hab => ?_⟩
  have habW : Icc a b ⊆ W := hab.trans hKW
  obtain ⟨h₁, h₂, E, hE, hgood, hvol, hW⟩ := h.2 a b hab
  refine ⟨fun s hs => ⟨⟨⟨(P none).subset (h₁ hs).1, habW hs.2⟩, (h₁ hs).1⟩, (h₁ hs).2⟩,
    h₂.mono fun n hn s hs => ⟨⟨⟨(P _).subset (hn hs).1, habW hs.2⟩, (hn hs).1⟩, (hn hs).2⟩,
    E, fun n => ⟨(hE n).1, fun s hs => ⟨⟨((hE n).2 hs).1, habW ((hE n).2 hs).2⟩,
      ((hE n).2 hs).2⟩⟩, hgood.mono fun n hn => ⟨?_, ?_, ?_⟩, hvol,
    fun ε hε => (hW ε hε).mono fun n hn => ?_⟩
  · rintro s ⟨⟨hJ, hs⟩, ⟨⟨-, hP⟩, hst⟩⟩
    obtain ⟨⟨⟨hP', hst'⟩, hA, hs'⟩, hsE⟩ := hn.1 ⟨⟨hJ, hs⟩, hP, hst⟩
    exact ⟨⟨⟨⟨⟨(P _).subset hP', habW hs⟩, hP'⟩, hst'⟩, ⟨hA, habW hs⟩, hs'⟩, hsE⟩
  · ext s
    constructor
    · rintro ⟨⟨⟨⟨-, hP⟩, hst⟩, ⟨hA, hsW⟩, hs⟩, hsE⟩
      obtain ⟨⟨⟨hP', hst'⟩, hA', hs'⟩, hsE'⟩ :=
        (Set.ext_iff.mp hn.2.1 s).mp ⟨⟨⟨hP, hst⟩, hA, hs⟩, hsE⟩
      exact ⟨⟨⟨⟨⟨(P none).subset hP', hsW⟩, hP'⟩, hst'⟩, ⟨hA', hsW⟩, hs'⟩, hsE'⟩
    · rintro ⟨⟨⟨⟨-, hP⟩, hst⟩, ⟨hA, hsW⟩, hs⟩, hsE⟩
      obtain ⟨⟨⟨hP', hst'⟩, hA', hs'⟩, hsE'⟩ :=
        (Set.ext_iff.mp hn.2.1 s).mpr ⟨⟨⟨hP, hst⟩, hA, hs⟩, hsE⟩
      exact ⟨⟨⟨⟨⟨(P _).subset hP', hsW⟩, hP'⟩, hst'⟩, ⟨hA', hsW⟩, hs'⟩, hsE'⟩
  · rintro s ⟨⟨⟨⟨-, hP⟩, hst⟩, ⟨hA, hsW⟩, hs⟩, hsE⟩
    have hc := hn.2.2 ⟨⟨⟨hP, hst⟩, hA, hs⟩, hsE⟩
    exact ⟨⟨⟨⟨hc.1.1, ⟨(P _).subset (C.subset_domain _ hc.1.1), hsW⟩,
        C.subset_domain _ hc.1.1⟩, ⟨hA, hsW⟩⟩, ⟨⟨hA, hsW⟩, hs⟩⟩,
      ⟨⟨⟨hc.2.1, ⟨(P none).subset (C.subset_domain _ hc.2.1), hsW⟩,
        C.subset_domain _ hc.2.1⟩, ⟨hA, hsW⟩⟩, ⟨⟨hA, hsW⟩, hs⟩⟩⟩
  · intro s hs₁ hs₀ hc hsE
    exact hn s ⟨hs₁.1.2, hs₁.2⟩ ⟨hs₀.1.2, hs₀.2⟩
      ⟨⟨hc.1.1.1.1, hc.1.2.1.1, hc.1.2.2⟩, ⟨hc.2.1.1.1, hc.2.2.1.1, hc.2.2.2⟩⟩ hsE

/-- **Pairs of the past converge under whole-domain convergence** (journal Section 6.8, before
Theorem 6.24, by journal Theorems 6.19 and 6.18 (ii)). Let metric flow pairs over intervals
converge within a correspondence on the whole limit domain (journal Definition 6.1), uniformly
over `J`, all flows being H-concentrated for one `H`, and let `t` be an actual time of every
pair. Every point `x` of the limit slice at `t` is the limit within the correspondence, uniformly
over `J`, of points `xs` of the source slices at `t`, on the compact intervals of the closed hull
`I none ∩ (-∞, t)` of the open past, including those reaching a closed left endpoint of the limit
interval missed by the sources; and for every window `[a, t]` of the limit interval with `a < t`
and room `a' < a` in the limit interval, the window eventually lies in the source intervals and
the pairs of the past of the points `xs`, restricted to the window, converge to the pair of the
past of `x` in the intrinsic distance. No compact interval of the limit interval is assumed to lie
eventually in the source intervals. -/
theorem ConvergesWithin.exists_tendsto_fDistance_pointedPast (h : ConvergesWithin P C J)
    (hI : ∀ o, (I o).OrdConnected) {H : ℝ≥0} (hH : ∀ o, (P o).flow.IsHConcentrated H) {t : ℝ}
    (ht : ∀ o, t ∈ (P o).times) (x : (P none).flow.Slice ⟨t, ht none⟩) :
    ∃ xs : ∀ o, (P o).flow.Slice ⟨t, ht o⟩, xs none = x ∧
      C.PointConvergesWithinIn (fun o => ⟨t, ht o⟩) xs J (I none ∩ Iio t) ∧
      ∀ a < t, (∃ a' < a, a' ∈ I none) → ∀ ha : Icc a t ⊆ I none, ∀ ε : ℝ≥0∞, 0 < ε →
        ∀ᶠ n in atTop, ∃ hn : Icc a t ⊆ I (some n) ∩ Iic t,
          fDistance (((P (some n)).pointedPast ⟨t, ht (some n)⟩ (xs (some n))).restrict hn)
            (((P none).pointedPast ⟨t, ht none⟩ x).restrict fun _ hs => ⟨ha hs, hs.2⟩) ∅ <
            ε := by
  classical
  -- journal Theorem 6.19 on the closed hull, from whole-domain convergence
  obtain ⟨xs, hxs, hpt⟩ := h.exists_pointConvergesWithinIn (fun _ => t) ht (hI none) hH
    tendsto_const_nhds x
  refine ⟨xs, hxs, hpt, fun a hat ⟨a', haa, ha'I⟩ ha ε hε => ?_⟩
  subst hxs
  -- the pairs restricted to the past with room converge on compact time-intervals
  have htW : t ∈ pastWithRoom (I none) t := self_mem_pastWithRoom _ _
  have ht' : ∀ o, t ∈ (restrictFamily P (pastWithRoom (I none) t) o).times :=
    fun o => ⟨⟨(P o).subset (ht o), htW⟩, ht o⟩
  have h' := h.convergesWithinOnCompacts_restrictFamily hI
    (Eventually.of_forall fun n => (P (some n)).subset (ht (some n)))
  have hI' : (I none ∩ pastWithRoom (I none) t).OrdConnected :=
    (hI none).inter (ordConnected_pastWithRoom _ _)
  have hH' : ∀ o, (restrictFamily P (pastWithRoom (I none) t) o).flow.IsHConcentrated H :=
    fun o => IsHConcentrated.restrict _ (hH o) inter_subset_right
  -- the same points converge for the restricted pairs
  have hpt' := pointConvergesWithinIn_restrictFamily
    (K := (I none ∩ pastWithRoom (I none) t) ∩ Iio t) (fun _ hs => hs.1.2) ht htW
    (hpt.mono fun _ hs => ⟨hs.1.1, hs.2⟩)
  have haW : Icc a t ⊆ I none ∩ pastWithRoom (I none) t :=
    fun s hs => ⟨ha hs, hs.2, Or.inr ⟨a', ha'I, haa.trans_le hs.1⟩⟩
  -- journal Theorem 6.18 (ii) for the restricted pairs, on the window `[a, t]`
  let S : Option ℕ → Set ℝ := fun o => (restrictFamily P (pastWithRoom (I none) t) o).times ∩ Iio t
  have hS : ∀ o, S o ⊆ (restrictFamily P (pastWithRoom (I none) t) o).times :=
    fun _ => inter_subset_left
  let μ : ∀ o, ((restrictFamily P (pastWithRoom (I none) t) o).flow.restrict
      (hS o)).ConjugateHeatFlow := fun o =>
    (restrictFamily P (pastWithRoom (I none) t) o).flow.kernelFlowFrom ⟨t, ht' o⟩ (xs o)
      inter_subset_left fun _ hs => hs.2.le
  have hμ : ConjugateFlowConvergesWithinOnCompactsIn (restrictCorrespondence C
      (pastWithRoom (I none) t)) S hS μ J ((I none ∩ pastWithRoom (I none) t) ∩ Iio t) :=
    hpt'.2.congr_flows fun o => conjugateFlowFrom_dirac _ _ _ _ _
  have hIoo : Ioo a t ⊆ I none ∩ pastWithRoom (I none) t := Ioo_subset_Icc_self.trans haW
  have hlim := (h'.mono (empty_subset J)).tendsto_fDistanceWithin_truncate_of_hull hI' hS
    (fun _ _ hs _ ht'' hst => ⟨hs, hst.trans_lt ht''.2⟩) hμ hat hIoo
    (fun s hs => ⟨hIoo hs, hs.2⟩) subset_rfl (fun _ hs => mem_Iic.mpr (le_of_lt hs.2))
    (fun _ hs => absurd hs.1 (notMem_empty _))
    (fun s hs _ => by
      obtain ⟨z, hz⟩ := (restrictFamily P (pastWithRoom (I none) t) none).flow.exists_isHCenter
        (hH' none) ⟨s, hs.1⟩ ⟨t, ht' none⟩ hs.2.le (xs none)
      refine ⟨z, ?_⟩
      rw [wassersteinOnePrimal_comm]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((restrictFamily P (pastWithRoom (I none) t) none).flow.wassersteinOnePrimal_le_of_isHCenter
          _ _ _ hz))
    haW
  filter_upwards [(h' a t haW).2.1, hlim.eventually_lt_const hε] with n hn hd
  refine ⟨fun _ hs => ⟨(hn.1 hs).1, hs.2⟩, ?_⟩
  have hnull : volume (Icc a t \
      (((A ∩ pastWithRoom (I none) t) ∩ S none) ∩ Icc a t)) = 0 := by
    refine measure_mono_null (fun s hs => ?_) (measure_union_null (measure_union_null h.1
      (P none).null_compl) (measure_singleton t))
    by_cases hsA : s ∈ A
    · by_cases hsP : s ∈ (P none).times
      · refine Or.inr (le_antisymm hs.1.2 (not_lt.mp fun hst => hs.2 ?_))
        exact ⟨⟨⟨hsA, (haW hs.1).2⟩, ⟨haW hs.1, hsP⟩, hst⟩, hs.1⟩
      · exact Or.inl (Or.inr ⟨ha hs.1, hsP⟩)
    · exact Or.inl (Or.inl ⟨ha hs.1, hsA⟩)
  -- the support transport, through the widening to the original open pasts
  have hTU : ∀ o, S o ⊆ (P o).times ∩ Iio t := fun _ _ hs => ⟨hs.1.2, hs.2⟩
  let C' : Correspondence.{u, v}
      (fun o => (P o).flow.restrict ((hTU o).trans inter_subset_left))
      (((A ∩ pastWithRoom (I none) t) ∩ S none) ∩ Icc a t) :=
    ((restrictCorrespondence C (pastWithRoom (I none) t)).truncate S hS
      (inter_subset_left : (A ∩ pastWithRoom (I none) t) ∩ S none ⊆
        A ∩ pastWithRoom (I none) t)).restrictTime inter_subset_left
  refine lt_of_le_of_lt ?_ hd
  refine (fDistance_mono_retained _ _ (empty_subset (((∅ ∩ S none) ∩ Icc a t) ∩ Icc a t))).trans ?_
  refine (Correspondence.fDistance_pointedPastPairIn_restrict_le
    (t₀ := fun o => (⟨t, ht o⟩ : (P o).times)) (fun o => xs o) (fun o => (P o).subset)
    (fun o => (P o).null_compl) (C'.widen hTU fun _ => inter_subset_left) (some n) none _ _
    measurableSet_Icc.nullMeasurableSet hnull _).trans ?_
  exact Correspondence.fDistanceWithin_widen_le (fun _ _ => rfl) (fun _ _ => rfl)

end Bamler.MetricFlowPair
