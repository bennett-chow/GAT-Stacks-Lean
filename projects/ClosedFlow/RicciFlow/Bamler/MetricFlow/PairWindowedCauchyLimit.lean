/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceWindowedLimit
import RicciFlow.Bamler.MetricFlow.CorrespondenceSequentialGluing
import RicciFlow.Bamler.MetricFlow.CorrespondenceBinaryModel
import RicciFlow.Bamler.MetricFlow.CorrespondenceWindow
import RicciFlow.Bamler.MetricFlow.PairConvergenceCompact
/-! # Windowed Cauchy sequences over varying intervals have one actual limit (W-2)

Journal Theorem 7.7 over varying intervals (Inventiones 2023, p. 1225; arXiv label
`Thm_compactness_CF_conv_timewise`), windowed route, step W-2: the pair wrapper of the windowed
limit engine `MetricFlow.Correspondence.exists_limit_flow_of_windowed_summable_comparisons`
(W-1). It is the varying, windowed analogue of main's
`exists_convergesWithin_of_increasing_cauchy`.

The original pairs `P n` live over VARYING ambient intervals `I n`. They are only compared on
compact windows `W k` of the limit ambient `A`, which exhaust every compact interval of `A`: the
restrictions of `P i` and `P j` to `W k` exist for all large `i, j` and are intrinsically Cauchy
on the retained sets `J k ⊆ W k`. The ambient `A` may have infinite measure (an unbounded past),
so no whole-ambient comparison need exist.

* `exists_subsequence_comparisons_of_windowed_cauchy`: a strict subsequence and ACTUAL adjacent
  comparisons of the restricted pairs on the windows, at prescribed radii;
* `liftRestrictedAdjacent`, `liftRestrictedAdjacentComparison`: such a comparison read for the
  ORIGINAL flows over the window;
* `exists_complete_correspondence_of_windowed_adjacent_comparisons`: ONE complete separable
  correspondence of the original flows over `A` carrying every adjacent comparison in its window
  restriction (lift, extension of the ambient by empty fibers, binary model, and main's generic
  sequential gluing `exists_complete_separable_sequential_gluing`);
* `varyingAdjoin`, `fDistanceWithin_varyingAdjoin_le`: the adjoined limit correspondence read
  for the varying family `varyingFamily`;
* `MetricFlow.Correspondence.fDistanceWithin_restrictTime_le_of_subset`: shrinking the window;
* `exists_limit_and_window_convergence_of_windowed_cauchy` and its exact form
  `exists_limit_of_windowed_cauchy` (W-2): ONE strict subsequence, ONE actual limit pair over
  `A` fully defined on `⋃ k, J k`, and ONE complete separable correspondence of the original
  flows and the limit realizing convergence on compact time-intervals
  (`ConvergesWithinOnCompacts`) for every retained set `J k`.

No limiting flow, kernel, probability or compatibility datum is assumed.
-/
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v

namespace Bamler.MetricFlow.Correspondence
variable {ι : Type*} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}

/-- **Shrinking the time window.** The within-distance in the restriction of a correspondence
to a smaller null-measurable window `B' ⊆ B`, retaining any `K ⊆ J ∩ B'`, is at most the
within-distance in the restriction to `B` retaining `J`. Every comparison is moved by
`AdmissibleComparison.toNestedRestriction`, with the original couplings. -/
theorem fDistanceWithin_restrictTime_le_of_subset (X : Correspondence.{u, v} F A) {i j : ι}
    {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {B B' J K : Set ℝ}
    (hB : B ⊆ A) (hB' : B' ⊆ A) (hB'B : B' ⊆ B) (hm : NullMeasurableSet B' volume)
    (hKJ : K ⊆ J ∩ B') :
    (X.restrictTime hB').fDistanceWithin i j μ ν K ≤
      (X.restrictTime hB).fDistanceWithin i j μ ν J :=
  le_fDistanceWithin fun _ D => fDistanceWithin_le_of_comparison
    ((D.toNestedRestriction hB hB' hB'B hm).monoRetained hKJ)

end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence

/-- **Windowed subsequence comparisons.** Original pairs over varying ambient intervals `I n`
whose restrictions to the windows `W k` are, for every `k`, eventually defined and intrinsically
Cauchy on `J k` have a strict subsequence `φ` with `W n ⊆ I (φ n)` and `W n ⊆ I (φ (n + 1))`,
and ACTUAL adjacent comparisons of the restrictions to `W n`, retaining `J n`, at any prescribed
positive radii.

Source: a windowed copy of `exists_subsequence_comparisons_of_increasing_cauchy`
(`PairIncreasingCauchy`). Exactly what changed: the pairs live over varying ambients `I n`
instead of one fixed ambient; the Cauchy hypothesis is on the restrictions to `W k`, with the
inclusions `W k ⊆ I i`, `W k ⊆ I j` provided existentially, and with a strict bound `< ε` for
`ε : ℝ≥0∞` instead of `≤ ENNReal.ofReal ε` for real `ε`; in the proof the threshold is
`ENNReal.ofReal (r n)` instead of `r n / 2`; the inclusion witnesses along the subsequence are
returned. -/
theorem exists_subsequence_comparisons_of_windowed_cauchy {I : ℕ → Set ℝ}
    (P : ∀ n, MetricFlowPair.{u} (I n)) (W J : ℕ → Set ℝ)
    (hc : ∀ k, ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      ∃ (hi : W k ⊆ I i) (hj : W k ⊆ I j),
        fDistance ((P i).restrict hi) ((P j).restrict hj) (J k) < ε)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (hi : ∀ n, W n ⊆ I (φ n)) (hj : ∀ n, W n ⊆ I (φ (n + 1)))
      (C : ∀ n, BinaryCorrespondence.{u, u} ((P (φ n)).restrict (hi n))
        ((P (φ (n + 1))).restrict (hj n))),
      Nonempty (∀ n, (C n).AdmissibleComparison false true
        ((P (φ n)).restrict (hi n)).conjugate ((P (φ (n + 1))).restrict (hj n)).conjugate
        (J n) (r n)) := by
  classical
  choose N hN using fun n => hc n (ENNReal.ofReal (r n)) (ENNReal.ofReal_pos.mpr (hr n))
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun n m => max (N (n + 1)) (m + 1))
  have hφ : StrictMono φ := by
    apply strictMono_nat_of_lt_succ
    intro n
    change φ n < max (N (n + 1)) (φ n + 1)
    exact (Nat.lt_succ_self (φ n)).trans_le (le_max_right _ _)
  have hNφ (n : ℕ) : N n ≤ φ n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left _ _
  have hex (n : ℕ) := hN n (φ n) (hNφ n) (φ (n + 1))
    ((hNφ n).trans (hφ.monotone (Nat.le_succ n)))
  choose hi hj hd using hex
  have hex' (n : ℕ) : ∃ C : BinaryCorrespondence.{u, u} ((P (φ n)).restrict (hi n))
      ((P (φ (n + 1))).restrict (hj n)), Nonempty (C.AdmissibleComparison false true
        ((P (φ n)).restrict (hi n)).conjugate ((P (φ (n + 1))).restrict (hj n)).conjugate
        (J n) (r n)) := by
    obtain ⟨C, a, ⟨B⟩, ha⟩ := (fDistance_lt_iff_comparison _ _ (J n)).mp (hd n)
    exact ⟨C, ⟨B.monoRadius ((ENNReal.ofReal_lt_ofReal_iff (hr n)).mp ha).le⟩⟩
  choose C hC using hex'
  exact ⟨φ, hφ, hi, hj, C, ⟨fun n => Classical.choice (hC n)⟩⟩

/-- A binary correspondence of two consecutive ORIGINAL pairs, both restricted to a common
window `W`, read as a correspondence of their original flows over that window. (The analogue,
for consecutive original pairs over varying ambients, of `liftRestrictedVarying` and of main's
private `adjacentCorrespondence` in `PairSequentialComparisons`.) -/
def liftRestrictedAdjacent {I : ℕ → Set ℝ} {W : Set ℝ} (P : ∀ n, MetricFlowPair.{u} (I n))
    (n : ℕ) (h₁ : W ⊆ I n) (h₂ : W ⊆ I (n + 1))
    (C : BinaryCorrespondence.{u, v} ((P n).restrict h₁) ((P (n + 1)).restrict h₂)) :
    MetricFlow.Correspondence.{u, v} (fun b => (P (adjacentIndex n b)).flow) W where
  Space := C.Space
  metric := C.metric
  times := C.times
  subset_domain b := by cases b <;> exact fun t ht => (C.subset_domain _ ht).2
  subset_ambient := C.subset_ambient
  embedding b := by cases b <;> exact C.embedding _
  isometry_embedding b := by cases b <;> exact C.isometry_embedding _

/-- The same actual comparison, read for the original flows: radius, exceptional set,
retained set and couplings are unchanged. -/
def liftRestrictedAdjacentComparison {I : ℕ → Set ℝ} {W : Set ℝ}
    (P : ∀ n, MetricFlowPair.{u} (I n)) (n : ℕ) (h₁ : W ⊆ I n) (h₂ : W ⊆ I (n + 1))
    (C : BinaryCorrespondence.{u, v} ((P n).restrict h₁) ((P (n + 1)).restrict h₂))
    {J : Set ℝ} {r : ℝ}
    (B : C.AdmissibleComparison false true ((P n).restrict h₁).conjugate
      ((P (n + 1)).restrict h₂).conjugate J r) :
    (liftRestrictedAdjacent P n h₁ h₂ C).AdmissibleComparison false true
      (P n).conjugate (P (n + 1)).conjugate J r :=
  ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
    B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩

/-- **ONE correspondence carrying windowed adjacent comparisons.** Actual comparisons of
consecutive original pairs over varying ambients, restricted to measurable windows
`W n ⊆ A` and retaining `J n ⊆ W n`, are placed in ONE complete separable source-universe
correspondence of the ORIGINAL flows over `A`: each comparison becomes an actual comparison of
the same radius, retaining `J n`, in the restriction of that correspondence to the window
`A ∩ W n`.

Source: the windowed analogue of `exists_complete_correspondence_of_adjacent_comparisons`
(`PairSequentialComparisons`), reusing main's generic gluing
`exists_complete_separable_sequential_gluing` (not copied). Exactly what changed: the
comparisons are between restrictions to windows of pairs over varying ambients; each is first
lifted to the original flows (`liftRestrictedAdjacent`) and extended to the ambient `A` by
empty fibers (`extendAmbient`, `AdmissibleComparison.extendAmbientWindow`), the binary model is
taken after this extension and the comparison is pulled back to it in the window; the glued
comparisons live in the window restrictions `D.restrictTime (A ∩ W n ⊆ A)`; exactness of the
exceptional sets and couplings is not stated. -/
theorem exists_complete_correspondence_of_windowed_adjacent_comparisons {I : ℕ → Set ℝ}
    {A : Set ℝ} (P : ∀ n, MetricFlowPair.{u} (I n)) (W J : ℕ → Set ℝ) (hWA : ∀ n, W n ⊆ A)
    (hWm : ∀ n, MeasurableSet (W n)) (hJW : ∀ n, J n ⊆ W n)
    (hi : ∀ n, W n ⊆ I n) (hj : ∀ n, W n ⊆ I (n + 1))
    (C : ∀ n, BinaryCorrespondence.{u, v} ((P n).restrict (hi n)) ((P (n + 1)).restrict (hj n)))
    {r : ℕ → ℝ}
    (B : ∀ n, (C n).AdmissibleComparison false true ((P n).restrict (hi n)).conjugate
      ((P (n + 1)).restrict (hj n)).conjugate (J n) (r n)) :
    ∃ D : MetricFlow.Correspondence.{u, u} (fun n => (P n).flow) A,
      (∀ t, CompleteSpace (D.Space t)) ∧ (∀ t, SeparableSpace (D.Space t)) ∧
      Nonempty (∀ n, (D.restrictTime (inter_subset_left : A ∩ W n ⊆ A)).AdmissibleComparison
        n (n + 1) (P n).conjugate (P (n + 1)).conjugate (J n) (r n)) := by
  classical
  have hAW (n : ℕ) : A ∩ W n ⊆ A := inter_subset_left
  let E (n : ℕ) := (liftRestrictedAdjacent P n (hi n) (hj n) (C n)).extendAmbient (hWA n)
  let BE (n : ℕ) : ((E n).restrictTime (hAW n)).AdmissibleComparison false true
      (P n).conjugate (P (n + 1)).conjugate (J n ∩ W n) (r n) :=
    (liftRestrictedAdjacentComparison P n (hi n) (hj n) (C n) (B n)).extendAmbientWindow
      (hWA n) (hWm n) subset_rfl
  choose M htimes _ hsep ha using fun n => (E n).exists_binary_model
  let a (n : ℕ) := Classical.choice (ha n)
  let BM (n : ℕ) : ((M n).restrictTime (hAW n)).AdmissibleComparison false true
      (P n).conjugate (P (n + 1)).conjugate (J n) (r n) :=
    ((BE n).comapAmbient ((a n).restrictTime (hAW n))
      (fun b t ht => ⟨by rw [htimes n b]; exact ht.1, ht.2⟩)).monoRetained
      (fun t ht => ⟨ht, hJW n ht⟩)
  let : ∀ n t, SeparableSpace ((M n).Space t) := hsep
  obtain ⟨G, hGc, hGs, -, -, ⟨aG⟩⟩ :=
    exists_complete_separable_sequential_gluing (F := fun n => (P n).flow) M
  refine ⟨G, hGc, hGs, ⟨fun n => ?_⟩⟩
  let e' : AmbientEmbedding ((M n).restrictTime (hAW n))
      ((G.restrictTime (hAW n)).reindex (adjacentIndex n)) := (aG n).restrictTime (hAW n)
  exact ((BM n).mapAmbient e').ofReindex (C := G.restrictTime (hAW n)) (adjacentIndex n)

/-- A correspondence of the original flows over `A` with an actual limit pair `Q` adjoined
through isometric maps into the SAME ambient slices, read as a correspondence of the varying
family `varyingFamily P Q`. The original embedding domains and maps are retained exactly; the
limit is embedded on its entire actual time domain. (The same data as
`MetricFlow.Correspondence.adjoinFlow` with the varying-family indexing.) -/
def varyingAdjoin {I : ℕ → Set ℝ} {A : Set ℝ} (P : ∀ n, MetricFlowPair.{u} (I n))
    (D : MetricFlow.Correspondence.{u, v} (fun n => (P n).flow) A) (Q : MetricFlowPair.{u} A)
    (e : ∀ t, Q.flow.Slice t → D.Space ⟨t, Q.subset t.property⟩) (he : ∀ t, Isometry (e t)) :
    MetricFlow.Correspondence.{u, v} (fun o => (varyingFamily P Q o).flow) A where
  Space := D.Space
  metric := D.metric
  times o := match o with | none => Q.times | some n => D.times n
  subset_domain o := by
    cases o with
    | none => exact subset_rfl
    | some n => exact D.subset_domain n
  subset_ambient o := by
    cases o with
    | none => exact Q.subset
    | some n => exact D.subset_ambient n
  embedding o := by
    cases o with
    | none => exact e
    | some n => exact D.embedding n
  isometry_embedding o := by
    cases o with
    | none => exact he
    | some n => exact D.isometry_embedding n

/-- The limit is embedded on its entire actual time domain. -/
theorem varyingAdjoin_times_none {I : ℕ → Set ℝ} {A : Set ℝ}
    (P : ∀ n, MetricFlowPair.{u} (I n))
    (D : MetricFlow.Correspondence.{u, v} (fun n => (P n).flow) A) (Q : MetricFlowPair.{u} A)
    (e : ∀ t, Q.flow.Slice t → D.Space ⟨t, Q.subset t.property⟩) (he : ∀ t, Isometry (e t)) :
    (varyingAdjoin P D Q e he).times none = Q.times := rfl

/-- Every original flow keeps its embedding domain exactly. -/
theorem varyingAdjoin_times_some {I : ℕ → Set ℝ} {A : Set ℝ}
    (P : ∀ n, MetricFlowPair.{u} (I n))
    (D : MetricFlow.Correspondence.{u, v} (fun n => (P n).flow) A) (Q : MetricFlowPair.{u} A)
    (e : ∀ t, Q.flow.Slice t → D.Space ⟨t, Q.subset t.property⟩) (he : ∀ t, Isometry (e t))
    (n : ℕ) : (varyingAdjoin P D Q e he).times (some n) = D.times n := rfl

/-- In every time restriction, the within-distance of an original flow to the limit in the
varying-family reading is at most the one in the adjoined correspondence: every actual
comparison is the same data. -/
theorem fDistanceWithin_varyingAdjoin_le {I : ℕ → Set ℝ} {A K : Set ℝ}
    (P : ∀ n, MetricFlowPair.{u} (I n))
    (D : MetricFlow.Correspondence.{u, v} (fun n => (P n).flow) A) (Q : MetricFlowPair.{u} A)
    (e : ∀ t, Q.flow.Slice t → D.Space ⟨t, Q.subset t.property⟩) (he : ∀ t, Isometry (e t))
    (hK : K ⊆ A) (n : ℕ) (J : Set ℝ) :
    ((varyingAdjoin P D Q e he).restrictTime hK).fDistanceWithin (some n) none
        (P n).conjugate Q.conjugate J ≤
      ((D.adjoinFlow Q.subset Q.flow e he).restrictTime hK).fDistanceWithin (some n) none
        (P n).conjugate Q.conjugate J := by
  refine MetricFlow.Correspondence.le_fDistanceWithin fun r B => ?_
  let B' : ((varyingAdjoin P D Q e he).restrictTime hK).AdmissibleComparison (some n) none
      (P n).conjugate Q.conjugate J r :=
    ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
      B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩
  exact MetricFlow.Correspondence.fDistanceWithin_le_of_comparison B'

/-- **Windowed Cauchy limit, with window convergence (W-2, strong form).** Let `A` be an
order-connected ambient, possibly of infinite measure, and `W k ⊆ A` an increasing family of
compact order-connected windows exhausting every compact interval of `A`, with increasing
retained sets `J k ⊆ W k`. Let the original pairs `P n` over varying ambients `I n` have, for
every `k`, restrictions to `W k` that eventually exist and are intrinsically Cauchy on `J k`.
Then there are ONE strict subsequence `φ` with every `W n ⊆ I (φ n)`, ONE actual limit pair `Q`
over `A` fully defined on `⋃ k, J k`, and ONE complete separable correspondence `C` of the
original flows of the subsequence and the limit, embedding the entire actual limit domain, such
that for every `k` the whole subsequence converges to `Q` within `C` restricted to the window
`A ∩ W k`, uniformly on `J k`, and converges on compact time-intervals
(`ConvergesWithinOnCompacts`) retaining `J k`. -/
theorem exists_limit_and_window_convergence_of_windowed_cauchy {I : ℕ → Set ℝ} {A : Set ℝ}
    (hA : A.OrdConnected) (P : ∀ n, MetricFlowPair.{u} (I n))
    (W : ℕ → Set ℝ) (hW : Monotone W) (hWc : ∀ k, IsCompact (W k) ∧ (W k).OrdConnected)
    (hWA : ∀ k, W k ⊆ A) (hexh : ∀ a b, Icc a b ⊆ A → ∃ k, Icc a b ⊆ W k)
    (J : ℕ → Set ℝ) (hJ : Monotone J) (hJW : ∀ k, J k ⊆ W k)
    (hc : ∀ k, ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      ∃ (hi : W k ⊆ I i) (hj : W k ⊆ I j),
        fDistance ((P i).restrict hi) ((P j).restrict hj) (J k) < ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n, W n ⊆ I (φ n)) ∧
      ∃ Q : MetricFlowPair.{u} A, Q.IsFullyDefinedOn (⋃ k, J k) ∧
      ∃ C : MetricFlow.Correspondence.{u, u}
          (fun o => (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q o).flow) A,
        (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
        C.times none = Q.times ∧
        (∀ k, Tendsto (fun n => (C.restrictTime (inter_subset_left : A ∩ W k ⊆ A)).fDistanceWithin
          (some n) none (P (φ n)).conjugate Q.conjugate (J k)) atTop (𝓝 0)) ∧
        ∀ k, ConvergesWithinOnCompacts
          (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C (J k) := by
  classical
  let r (n : ℕ) : ℝ := (1 / 2) ^ n
  have hpos (n : ℕ) : 0 < r n := pow_pos (by norm_num) n
  have hr : (∑' n, ENNReal.ofReal (r n)) ≠ ∞ := by
    simp only [r, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (tsum_geometric_lt_top.mpr (by norm_num)).ne
  have hr2 : (∑' n, ENNReal.ofReal (r n ^ 2)) ≠ ∞ := by
    simp_rw [r, pow_right_comm (1 / 2 : ℝ) _ 2, ENNReal.ofReal_pow (sq_nonneg _)]
    exact (tsum_geometric_lt_top.mpr (by norm_num)).ne
  obtain ⟨φ, hφ, hi, hj, C₀, ⟨B₀⟩⟩ :=
    exists_subsequence_comparisons_of_windowed_cauchy P W J hc r hpos
  have hWm (n : ℕ) : MeasurableSet (W n) := (hWc n).1.isClosed.measurableSet
  obtain ⟨D, hDc, hDs, ⟨B⟩⟩ := exists_complete_correspondence_of_windowed_adjacent_comparisons
    (I := I ∘ φ) (fun n => P (φ n)) W J hWA hWm hJW hi hj C₀ B₀
  let := hDc
  let := hDs
  have hcover : A ⊆ ⋃ n, W n := fun t ht => by
    obtain ⟨k, hk⟩ := hexh t t (by rw [Icc_self]; exact singleton_subset_iff.mpr ht)
    exact mem_iUnion.mpr ⟨k, hk ⟨le_rfl, le_rfl⟩⟩
  obtain ⟨L, hLA, hJL, hnull, G, ν, e, he, hfull, hlim⟩ :=
    D.exists_limit_flow_of_windowed_summable_comparisons (fun n => (P (φ n)).conjugate)
      hA.measurableSet W hW hWm hcover J hJ B hr hr2
  let Q : MetricFlowPair.{u} A := ⟨L, hLA, hnull, G, ν, hfull⟩
  let C := varyingAdjoin (I := I ∘ φ) (fun n => P (φ n)) D Q e he
  have hwin (k : ℕ) : Tendsto (fun n => (C.restrictTime
      (inter_subset_left : A ∩ W k ⊆ A)).fDistanceWithin (some n) none (P (φ n)).conjugate
        Q.conjugate (J k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim k) (fun _ => bot_le)
      fun n => fDistanceWithin_varyingAdjoin_le (I := I ∘ φ) (fun n => P (φ n)) D Q e he
        inter_subset_left n (J k)
  refine ⟨φ, hφ, hi, Q, hJL, C, hDc, hDs, rfl, hwin, fun k => ?_⟩
  refine (convergesWithinOnCompacts_iff _ _ _).mpr fun a b hab => ⟨?_, ?_, ?_⟩
  · change Icc a b ⊆ A at hab
    rw [sdiff_eq_empty.mpr hab, measure_empty]
  · obtain ⟨k', hk'⟩ := hexh a b hab
    filter_upwards [eventually_ge_atTop k'] with n hn
    exact (hk'.trans (hW hn)).trans (hi n)
  · obtain ⟨k', hk'⟩ := hexh a b hab
    let K := max k k'
    have hbound (n : ℕ) :
        (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)).fDistanceWithin (some n) none
          (P (φ n)).conjugate Q.conjugate (J k ∩ Icc a b) ≤
        (C.restrictTime (inter_subset_left : A ∩ W K ⊆ A)).fDistanceWithin (some n) none
          (P (φ n)).conjugate Q.conjugate (J K) :=
      C.fDistanceWithin_restrictTime_le_of_subset inter_subset_left inter_subset_left
        (inter_subset_inter_right _ (hk'.trans (hW (le_max_right k k'))))
        (hA.measurableSet.inter measurableSet_Icc).nullMeasurableSet
        fun t ht => ⟨hJ (le_max_left k k') ht.1, hWA k (hJW k ht.1), ht.2⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hwin K)
      (fun _ => bot_le) hbound

/-- **Windowed Cauchy limit over varying intervals (W-2).** Let `A` be an order-connected
ambient, possibly of infinite measure, and `W k ⊆ A` an increasing family of compact
order-connected windows exhausting every compact interval of `A`, with increasing retained sets
`J k ⊆ W k`. Let the original pairs `P n` over varying ambients `I n` have, for every `k`,
restrictions to `W k` that eventually exist and are intrinsically Cauchy on `J k`. Then there
are ONE strict subsequence `φ`, ONE actual limit pair `Q` over `A` fully defined on
`⋃ k, J k`, and ONE complete separable correspondence of the original flows of the subsequence
and the limit in which, for every `k`, the subsequence converges to `Q` on compact
time-intervals (`ConvergesWithinOnCompacts`) retaining `J k`.

The exact form of `exists_limit_and_window_convergence_of_windowed_cauchy`. -/
theorem exists_limit_of_windowed_cauchy {I : ℕ → Set ℝ} {A : Set ℝ}
    (hA : A.OrdConnected) (P : ∀ n, MetricFlowPair.{u} (I n))
    (W : ℕ → Set ℝ) (hW : Monotone W) (hWc : ∀ k, IsCompact (W k) ∧ (W k).OrdConnected)
    (hWA : ∀ k, W k ⊆ A) (hexh : ∀ a b, Icc a b ⊆ A → ∃ k, Icc a b ⊆ W k)
    (J : ℕ → Set ℝ) (hJ : Monotone J) (hJW : ∀ k, J k ⊆ W k)
    (hc : ∀ k, ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      ∃ (hi : W k ⊆ I i) (hj : W k ⊆ I j),
        fDistance ((P i).restrict hi) ((P j).restrict hj) (J k) < ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Q : MetricFlowPair.{u} A, Q.IsFullyDefinedOn (⋃ k, J k) ∧
      ∃ C : MetricFlow.Correspondence.{u, u}
          (fun o => (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q o).flow) A,
        (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
        ∀ k, ConvergesWithinOnCompacts
          (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C (J k) := by
  obtain ⟨φ, hφ, -, Q, hQ, C, hcC, hsC, -, -, hconv⟩ :=
    exists_limit_and_window_convergence_of_windowed_cauchy hA P W hW hWc hWA hexh J hJ hJW hc
  exact ⟨φ, hφ, Q, hQ, C, hcC, hsC, hconv⟩

end Bamler.MetricFlowPair
