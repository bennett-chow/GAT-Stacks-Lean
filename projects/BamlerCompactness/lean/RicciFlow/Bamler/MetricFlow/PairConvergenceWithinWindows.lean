/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairConvergenceCompact
import RicciFlow.Bamler.MetricFlow.CorrespondenceTruncation
/-! # Whole-domain convergence on compact windows with room
Journal Definition 6.1 on the whole limit domain does not put every compact interval of the limit
interval `I none` eventually into the source intervals: the sources may miss a closed endpoint of
`I none` (the missing time is charged to the exceptional sets). It does so for every compact
window with ROOM on the left inside `I none` whose right endpoint is eventually a source time.

* `ConvergesWithin.eventually_Icc_subset`: if `[a', a] ⊆ I none` with `a' < a` and `b` eventually
  lies in the source intervals, then eventually `[a, b]` lies in them. An admissible comparison
  whose exceptional set has volume less than `a - a'` embeds some actual source time in `[a', a]`.
* `pastWithRoom K t`: the closed past of `t` in which every time other than `t` has an earlier
  point of `K`. For an interval `K ∋ t`, `K ∩ pastWithRoom K t` is `K ∩ (-∞, t]` without a
  possible left endpoint.
* `ConvergesWithin.convergesWithinOnCompacts_restrictFamily`: whole-domain convergence over
  intervals, with `t` eventually in the source intervals, gives convergence on compact
  time-intervals (the compact-interval form of journal Definition 6.1) of the pairs restricted to
  `pastWithRoom (I none) t`, in the same correspondence truncated there, uniformly over the
  same `J`.
-/
open Set Function MeasureTheory Filter
open scoped ENNReal Topology
universe u v
noncomputable section

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence

variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- Under whole-domain convergence (journal Definition 6.1), every nondegenerate interval
`[a', a]` of the limit domain eventually contains an actual source time. -/
theorem ConvergesWithin.eventually_exists_mem_times (h : ConvergesWithin P C J) {a' a : ℝ}
    (ha : a' < a) (hW : Icc a' a ⊆ I none) :
    ∀ᶠ n in atTop, ∃ s ∈ Icc a' a, s ∈ (P (some n)).times := by
  have hd : 0 < a - a' := sub_pos.mpr ha
  set δ : ℝ := min 1 ((a - a') / 2) with hδdef
  have hδ : 0 < δ := lt_min one_pos (half_pos hd)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδ₂ : δ ≤ (a - a') / 2 := min_le_right _ _
  filter_upwards [h.2.2.eventually_lt_const (ENNReal.ofReal_pos.mpr hδ)] with n hn
  obtain ⟨r, ⟨D⟩, hr⟩ := fDistanceWithin_lt_iff.mp hn
  have hrδ : r < δ := (ENNReal.ofReal_lt_ofReal_iff hδ).mp hr
  have hr₀ := D.positive
  by_contra hne
  simp only [not_exists, not_and] at hne
  have hsub : Icc a' a ⊆ D.exceptional ∪ (I none \ A) := by
    intro s hs
    by_contra hs'
    have hsA : s ∈ A := by
      by_contra hA
      exact hs' (Or.inr ⟨hW hs, hA⟩)
    exact hne s hs (C.subset_domain (some n) (D.defined ⟨hsA, fun he => hs' (Or.inl he)⟩).1)
  have hle : volume (Icc a' a) ≤ ENNReal.ofReal (r ^ 2) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [h.1, add_zero]; exact
      D.volume_le))
  rw [Real.volume_Icc] at hle
  have hlt : ENNReal.ofReal (r ^ 2) < ENNReal.ofReal (a - a') :=
    (ENNReal.ofReal_lt_ofReal_iff hd).mpr (by nlinarith)
  exact absurd hle (not_le.mpr hlt)

/-- **Windows with room** (journal Definition 6.1 on the whole domain, source intervals). If
`[a', a]` lies in the limit domain with `a' < a`, the source domains are intervals, and `b`
eventually lies in the source domains, then eventually `[a, b]` lies in the source domains. -/
theorem ConvergesWithin.eventually_Icc_subset (h : ConvergesWithin P C J)
    (hIs : ∀ n, (I (some n)).OrdConnected) {a' a b : ℝ} (ha : a' < a) (hW : Icc a' a ⊆ I none)
    (hb : ∀ᶠ n in atTop, b ∈ I (some n)) : ∀ᶠ n in atTop, Icc a b ⊆ I (some n) := by
  filter_upwards [h.eventually_exists_mem_times ha hW, hb] with n ⟨s, hs, hsn⟩ hbn
  exact (Icc_subset_Icc_left hs.2).trans ((hIs n).out ((P (some n)).subset hsn) hbn)

/-- The closed past of `t` in which every time other than `t` has an earlier point of `K`. For an
interval `K ∋ t`, the part `K ∩ pastWithRoom K t` is `K ∩ (-∞, t]` without a possible left
endpoint of `K`. -/
def pastWithRoom (K : Set ℝ) (t : ℝ) : Set ℝ := {s | s ≤ t ∧ (s = t ∨ ∃ a ∈ K, a < s)}

/-- The past with room is an interval. -/
theorem ordConnected_pastWithRoom (K : Set ℝ) (t : ℝ) : (pastWithRoom K t).OrdConnected := by
  refine ⟨fun x hx y hy z hz => ⟨hz.2.trans hy.1, ?_⟩⟩
  rcases hx.2 with rfl | ⟨a, ha, hax⟩
  · exact Or.inl (le_antisymm (hz.2.trans hy.1) hz.1)
  · exact Or.inr ⟨a, ha, hax.trans_le hz.1⟩

/-- The time `t` itself lies in its past with room. -/
theorem self_mem_pastWithRoom (K : Set ℝ) (t : ℝ) : t ∈ pastWithRoom K t :=
  ⟨le_rfl, Or.inl rfl⟩

/-- The pairs restricted to their parts of a time set `W`, over the ambient sets `I o ∩ W`. -/
def restrictFamily (P : ∀ o, MetricFlowPair.{u} (I o)) (W : Set ℝ) :
    ∀ o, MetricFlowPair.{u} (I o ∩ W) :=
  fun o => (P o).restrict inter_subset_left

/-- The correspondence of the pairs restricted to `W`: the same ambient slices and embeddings,
over the ambient time set `A ∩ W`. -/
def restrictCorrespondence (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    (W : Set ℝ) :
    MetricFlow.Correspondence.{u, v} (fun o => (restrictFamily P W o).flow) (A ∩ W) :=
  C.truncate (fun o => (I o ∩ W) ∩ (P o).times) (fun _ => inter_subset_right) inter_subset_left

/-- An actual comparison of the pairs transports to the restricted pairs on every compact window
inside `W`, with the window part of the exceptional set and the same couplings. -/
private def comparisonRestrict {W : Set ℝ} {a b : ℝ} (hab : Icc a b ⊆ W)
    (hm : NullMeasurableSet ((A ∩ W) ∩ Icc a b) volume) {n : ℕ} {r : ℝ}
    (D : C.AdmissibleComparison (some n) none (P (some n)).conjugate (P none).conjugate J r) :
    ((restrictCorrespondence C W).restrictTime
      (inter_subset_left : (A ∩ W) ∩ Icc a b ⊆ A ∩ W)).AdmissibleComparison (some n) none
      (restrictFamily P W (some n)).conjugate (restrictFamily P W none).conjugate
      (J ∩ Icc a b) r :=
  have hgood (s : ℝ) (hs : s ∈ ((A ∩ W) ∩ Icc a b) \ (D.exceptional ∩ ((A ∩ W) ∩ Icc a b))) :
      s ∈ A \ D.exceptional := ⟨hs.1.1.1, fun he => hs.2 ⟨he, hs.1⟩⟩
  { positive := D.positive
    exceptional := D.exceptional ∩ ((A ∩ W) ∩ Icc a b)
    measurable_exceptional := D.measurable_exceptional.inter hm
    exceptional_subset := inter_subset_right
    retained := fun s hs =>
      ⟨⟨⟨(D.retained hs.1).1, hab hs.2⟩, hs.2⟩, fun he => (D.retained hs.1).2 he.1⟩
    defined := fun s hs => by
      obtain ⟨h₁, h₀⟩ := D.defined (hgood s hs)
      exact ⟨⟨⟨⟨h₁, ⟨(P (some n)).subset (C.subset_domain _ h₁), hs.1.1.2⟩,
          C.subset_domain _ h₁⟩, hs.1.1⟩, hs.1⟩,
        ⟨⟨⟨h₀, ⟨(P none).subset (C.subset_domain _ h₀), hs.1.1.2⟩, C.subset_domain _ h₀⟩,
          hs.1.1⟩, hs.1⟩⟩
    coupling := fun s => D.coupling ⟨s, hgood s s.2⟩
    isCoupling := fun s => D.isCoupling ⟨s, hgood s s.2⟩
    volume_le := (measure_mono inter_subset_left).trans D.volume_le
    kernel_cost_le := fun s s' hss' =>
      D.kernel_cost_le ⟨s, hgood s s.2⟩ ⟨s', hgood s' s'.2⟩ hss' }

/-- **Whole-domain convergence gives compact convergence with room.** Let metric flow pairs over
intervals converge within a correspondence on the whole limit domain (journal Definition 6.1),
uniformly over `J`, and let `t` eventually lie in the source intervals. Then the pairs restricted
to the past with room `pastWithRoom (I none) t` converge on compact time-intervals (the
compact-interval form of journal Definition 6.1) within the same correspondence truncated there,
uniformly over the same `J`. -/
theorem ConvergesWithin.convergesWithinOnCompacts_restrictFamily (h : ConvergesWithin P C J)
    (hI : ∀ o, (I o).OrdConnected) {t : ℝ} (ht : ∀ᶠ n in atTop, t ∈ I (some n)) :
    ConvergesWithinOnCompacts (restrictFamily P (pastWithRoom (I none) t))
      (restrictCorrespondence C (pastWithRoom (I none) t)) J := by
  refine (convergesWithinOnCompacts_iff _ _ J).mpr fun a b hab => ?_
  have habI : Icc a b ⊆ I none := fun s hs => (hab hs).1
  have habW : Icc a b ⊆ pastWithRoom (I none) t := fun s hs => (hab hs).2
  have hnull : volume (Icc a b \ A) = 0 := measure_mono_null (sdiff_subset_sdiff_left habI) h.1
  refine ⟨measure_mono_null (fun s (hs : s ∈ Icc a b \ (A ∩ pastWithRoom (I none) t)) =>
    (⟨hs.1, fun hA => hs.2 ⟨hA, habW hs.1⟩⟩ : s ∈ Icc a b \ A)) hnull, ?_, ?_⟩
  · rcases lt_or_ge b a with hba | hab'
    · exact Eventually.of_forall fun n s hs => absurd (hs.1.trans hs.2) (not_le.mpr hba)
    · have hbt : b ≤ t := (habW ⟨hab', le_rfl⟩).1
      rcases (habW ⟨le_rfl, hab'⟩).2 with hat | ⟨a', ha', haa⟩
      · filter_upwards [ht] with n hn s hs
        have hs' : s = t := le_antisymm (hs.2.trans hbt) (hat ▸ hs.1)
        exact ⟨hs' ▸ hn, habW hs⟩
      · filter_upwards [h.eventually_Icc_subset (fun n => hI (some n)) haa
          ((hI none).out ha' (habI ⟨le_rfl, hab'⟩)) ht] with n hn s hs
        exact ⟨hn ⟨hs.1, hs.2.trans hbt⟩, habW hs⟩
  · have hm : NullMeasurableSet ((A ∩ pastWithRoom (I none) t) ∩ Icc a b) volume := by
      have he : (A ∩ pastWithRoom (I none) t) ∩ Icc a b = Icc a b \ (Icc a b \ A) := by
        ext s
        refine ⟨fun hs => ⟨hs.2, fun h' => h'.2 hs.1.1⟩, fun hs => ⟨⟨?_, habW hs.1⟩, hs.1⟩⟩
        by_contra hA
        exact hs.2 ⟨hs.1, hA⟩
      rw [he]
      exact measurableSet_Icc.nullMeasurableSet.diff (NullMeasurableSet.of_null hnull)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.2.2 (fun _ => bot_le)
      fun n => le_fDistanceWithin fun r D => ?_
    exact MetricFlow.Correspondence.fDistanceWithin_le_of_comparison (comparisonRestrict habW hm D)

end Bamler.MetricFlowPair
