/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Topology.MetricSpace.LengthSpace
import RicciFlow.Bamler.MetricFlow.TwoPointApproximation
import RicciFlow.Bamler.MetricFlow.TimeContinuityCountable
import RicciFlow.Bamler.MetricFlow.Centers
import RicciFlow.Bamler.MetricFlow.Transport
import RicciFlow.MeasureTheory.WassersteinOne.DiracAmbient

/-!
# Intrinsic metric flows

Bamler, *Compactness theory of the space of super Ricci flows*, Invent. Math. 233 (2023),
Section 8, pp. 1236–1239 (arXiv 2008.09298v2, `sec_intrinsic`).

* `MetricFlow.IsIntrinsicAt`, `MetricFlow.IsIntrinsic`, `MetricFlow.IsAlmostAlwaysIntrinsic`:
  journal Definition 8.1. A flow is intrinsic at `t` when its slice is a length space
  (`IsLengthSpace`, with path length the variation of a path); almost always intrinsic when the
  non-intrinsic times form a Lebesgue-null subset of `ℝ`.
* `MetricFlow.isIntrinsicAt_of_isFutureContinuousAt`: journal Theorem 8.2
  (`Thm_alm_alw_intrinsic`), pointwise clause.
* `MetricFlow.countable_not_isIntrinsicAt`, `MetricFlow.isAlmostAlwaysIntrinsic_of_dense`:
  journal Theorem 8.2, the countability and almost-always clauses.
* `MetricFlow.isIntrinsicAt_of_isFutureContinuous`: the final "in particular" clause.

## Deviations from the printed Theorem 8.2

* **An actual later point.** The printed pointwise clause asserts intrinsicness at every
  `t ∈ I ∖ {sup I}` of future continuity. Here a later time `t' > t` with a nonempty slice is
  required, exactly as in the repository form of journal Proposition 4.14
  (`exists_two_point_approximations_of_futureContinuous_of_terminal`), on which the proof rests.
  Metric flows may have empty slices; if every slice after `t` is empty, future continuity at `t`
  and the repository's full-support convention hold vacuously while `X_t` is arbitrary (the
  journal's support of `X_t` is then not well defined). The printed clause then fails:
  `EmptyFuture.exists_not_isIntrinsicAt` (module `IntrinsicEmptyFuture`) is a `0`-concentrated
  flow of full support over `[0, 2]`, intrinsic except at `1`, future continuous at `1`, with a
  two-point slice at `1` and empty slices after `1`. For a flow over an interval, a nonempty
  slice at `t' > t` makes every slice in `[t, t']` nonempty. The almost-always clause is
  unaffected: at most one time has a nonempty slice and only empty later slices.
* **Full support** is used for the pointwise clause only at the time `t` itself, through the
  repository's intrinsic support `sliceSupport` (the whole slice when there is no later point).
* **Countable exceptional set.** The countable set comes from the repository form of journal
  Corollary 4.11 (`countable_not_isTimeContinuousAt_of_fullSupport`), which needs full support at
  every time; the printed corollary without it is refuted in the repository.
* The proof's display has `d_{t_i}(x_j, z_i)` for `d_t(x_j, z_i)`; here the distance is that of
  `X_t`.

## Remark 8.4

Journal Remark 8.4 says that intrinsicness at a fixed time does not pass to `𝔽`-limits, even
when the convergence is uniform at that time; its example is a singular Ricci flow on
`S² × S¹` with two simultaneous non-degenerate neckpinches (Angenent–Knopf), restricted to the
larger remaining component and its support. Singular Ricci flows (journal Theorem 3.37) are not
available in the repository, so the remark is recorded here as documentation only; it is not
formalized.
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ}

/-! ### Journal Definition 8.1 -/

/-- **Journal Definition 8.1**: a metric flow is intrinsic at time `t` when its time slice
`(X_t, d_t)` is a length space. -/
def IsIntrinsicAt (F : MetricFlow.{u} I) (t : I) : Prop :=
  IsLengthSpace (F.Slice t)

/-- **Journal Definition 8.1**: a metric flow is intrinsic when it is intrinsic at every time. -/
def IsIntrinsic (F : MetricFlow.{u} I) : Prop :=
  ∀ t, F.IsIntrinsicAt t

/-- **Journal Definition 8.1**: a metric flow is almost always intrinsic when the times at which
it is not intrinsic form a Lebesgue-null subset of `ℝ`. -/
def IsAlmostAlwaysIntrinsic (F : MetricFlow.{u} I) : Prop :=
  volume (Subtype.val '' {t : I | ¬ F.IsIntrinsicAt t}) = 0

/-- An intrinsic flow is almost always intrinsic. -/
theorem IsIntrinsic.isAlmostAlwaysIntrinsic {F : MetricFlow.{u} I} (h : F.IsIntrinsic) :
    F.IsAlmostAlwaysIntrinsic := by
  have hempty : {t : I | ¬ F.IsIntrinsicAt t} = ∅ :=
    eq_empty_of_forall_notMem fun t ht => ht (h t)
  simp [IsAlmostAlwaysIntrinsic, hempty]

/-- Countably many non-intrinsic times make a flow almost always intrinsic. -/
theorem isAlmostAlwaysIntrinsic_of_countable {F : MetricFlow.{u} I}
    (h : {t : I | ¬ F.IsIntrinsicAt t}.Countable) : F.IsAlmostAlwaysIntrinsic :=
  (h.image _).measure_zero _

/-- A flow is intrinsic at every time with an empty slice. -/
theorem isIntrinsicAt_of_isEmpty (F : MetricFlow.{u} I) (t : I) [IsEmpty (F.Slice t)] :
    F.IsIntrinsicAt t :=
  isLengthSpace_of_subsingleton

/-- Intrinsicness of a restriction is intrinsicness of the original flow at the same time. -/
@[simp] theorem isIntrinsicAt_restrict_iff (F : MetricFlow.{u} I) {J : Set ℝ} (hJI : J ⊆ I)
    (t : J) : (F.restrict hJI).IsIntrinsicAt t ↔ F.IsIntrinsicAt ⟨t, hJI t.2⟩ :=
  Iff.rfl

/-! ### Journal Theorem 8.2 -/

/-- The transport step of the proof of journal Theorem 8.2: a point `x` of an earlier slice, an
H-center `z` of a later point `m`, and any later point `y` satisfy
`d(x, z) ≤ d_{W₁}(ν_{y;s}, δ_x) + d(y, m) + √(H (t - s))`. -/
theorem edist_le_of_isHCenter (F : MetricFlow.{u} I) {H : ℝ≥0} {s t : I} (hst : s ≤ t)
    (x : F.Slice s) (y m : F.Slice t) {z : F.Slice s} (hz : F.IsHCenter H s t hst m z) :
    edist x z ≤ wassersteinOnePrimal (F.kernelProbability s t hst y)
        (Measure.dirac x).toProbabilityMeasure + edist y m +
      ENNReal.ofReal (Real.sqrt ((H : ℝ) * ((t : ℝ) - (s : ℝ)))) := by
  rw [← wassersteinOnePrimal_dirac_dirac_of_borel]
  calc wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
        (Measure.dirac z).toProbabilityMeasure
      ≤ wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
          (F.kernelProbability s t hst y) +
        (wassersteinOnePrimal (F.kernelProbability s t hst y)
          (F.kernelProbability s t hst m) +
        wassersteinOnePrimal (F.kernelProbability s t hst m)
          (Measure.dirac z).toProbabilityMeasure) :=
        (wassersteinOnePrimal_triangle _ _ _).trans
          (add_le_add le_rfl (wassersteinOnePrimal_triangle _ _ _))
    _ ≤ _ := by
        rw [← add_assoc, wassersteinOnePrimal_comm (Measure.dirac x).toProbabilityMeasure,
          wassersteinOnePrimal_comm (F.kernelProbability s t hst m)]
        exact add_le_add (add_le_add le_rfl (F.wassersteinOnePrimal_kernel_le_edist s t hst y m))
          (F.wassersteinOnePrimal_le_of_isHCenter s t hst hz)

/-- Over an order-connected time set, a dense set of times meets every interval `(t, t + δ)`
that stays below a later time `t'`. -/
theorem exists_mem_dense_between (hI : I.OrdConnected) {S : Set I} (hS : Dense S) {t t' : I}
    (htt' : t < t') {δ : ℝ} (hδ : 0 < δ) :
    ∃ s ∈ S, t < s ∧ s ≤ t' ∧ (s : ℝ) < t + δ := by
  set b := min (t' : ℝ) (t + δ) with hb
  have htb : (t : ℝ) < b := lt_min htt' (lt_add_of_pos_right _ hδ)
  have hmid : ((t : ℝ) + b) / 2 ∈ I :=
    hI.out t.2 t'.2 ⟨by linarith, by linarith [min_le_left (t' : ℝ) (t + δ)]⟩
  have hopen : IsOpen ((Subtype.val : I → ℝ) ⁻¹' Ioo (t : ℝ) b) :=
    isOpen_Ioo.preimage continuous_subtype_val
  obtain ⟨s, hsU, hsS⟩ := hS.inter_open_nonempty _ hopen
    ⟨⟨_, hmid⟩, by constructor <;> simp only <;> linarith⟩
  refine ⟨s, hsS, hsU.1, ?_, hsU.2.trans_le (min_le_right _ _)⟩
  exact Subtype.coe_le_coe.1 (hsU.2.le.trans (min_le_left _ _))

/-- **Journal Theorem 8.2**, pointwise clause. Let `X` be an `H`-concentrated metric flow over an
interval, intrinsic on a dense set of times, with full support at time `t`. If `X` is future
continuous at `t` and has a nonempty slice at some later time, then `X` is intrinsic at `t`.

Deviation (disclosed in the module docstring): the printed hypothesis `t < sup I` is replaced by
an actual later point, as in the repository form of journal Proposition 4.14; the printed full
support is used only at `t`. -/
theorem isIntrinsicAt_of_isFutureContinuousAt (F : MetricFlow.{u} I) (hI : I.OrdConnected)
    {H : ℝ≥0} (hF : F.IsHConcentrated H) {S : Set I} (hS : Dense S)
    (hSint : ∀ s ∈ S, F.IsIntrinsicAt s) {t : I} (hsupp : F.sliceSupport t = univ)
    (hc : F.IsFutureContinuousAt t) (hlater : ∃ t' : I, t < t' ∧ Nonempty (F.Slice t')) :
    F.IsIntrinsicAt t := by
  obtain ⟨t', htt', ⟨w⟩⟩ := hlater
  refine isLengthSpace_of_forall_exists_max_dist_le fun x₁ x₂ ε hε => ?_
  -- times of `S` decreasing to `t`, below `t'`
  have hτ (n : ℕ) := exists_mem_dense_between hI hS htt' (Nat.one_div_pos_of_nat (n := n))
  choose τ hτS hτt hτt' hτδ using hτ
  have hτlim : Tendsto (fun n => (τ n : ℝ)) atTop (𝓝 (t : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => (hτt n).le) fun n => (hτδ n).le
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  -- journal Proposition 4.14 in its repository form
  obtain ⟨y₁, y₂, hw₁, hw₂, hd⟩ := F.exists_two_point_approximations_of_futureContinuous_of_terminal
    hF t t' htt' hc τ (fun n => (hτt n).le) hτt' hτlim w x₁ x₂
    (hsupp ▸ mem_univ x₁) (hsupp ▸ mem_univ x₂)
  -- the eventual smallness of every error term
  have hε4 : (0 : ℝ) < ε / 4 := by positivity
  have hsq : Tendsto (fun n => Real.sqrt ((H : ℝ) * ((τ n : ℝ) - (t : ℝ)))) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (H : ℝ))).mul
      (hτlim.sub (tendsto_const_nhds (x := (t : ℝ))))).sqrt
    simpa only [sub_self, mul_zero, Real.sqrt_zero] using h
  obtain ⟨n, hn₁, hn₂, hnd, hnsq⟩ := ((hw₁.eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.2 hε4))).and ((hw₂.eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.2 hε4))).and ((hd.eventually
    (gt_mem_nhds (lt_add_of_pos_right (dist x₁ x₂) hε4))).and
    (hsq.eventually (gt_mem_nhds hε4))))).exists
  -- a midpoint at the intrinsic time `τ n` and an H-center of it at time `t`
  obtain ⟨m, hm⟩ := (hSint (τ n) (hτS n)).exists_max_dist_le (y₁ n) (y₂ n)
    (show (0 : ℝ) < ε / 8 by positivity)
  obtain ⟨z, hz⟩ := F.exists_isHCenter hF t (τ n) (hτt n).le m
  refine ⟨z, max_le ?_ ?_⟩
  · have h := F.edist_le_of_isHCenter (hτt n).le x₁ (y₁ n) m hz
    rw [edist_dist, edist_dist] at h
    have hlt : ENNReal.ofReal (dist x₁ z) ≤ ENNReal.ofReal (ε / 4) +
        ENNReal.ofReal (dist (y₁ n) m) + ENNReal.ofReal (ε / 4) :=
      h.trans (add_le_add (add_le_add hn₁.le le_rfl) (ENNReal.ofReal_le_ofReal hnsq.le))
    rw [← ENNReal.ofReal_add hε4.le dist_nonneg,
      ← ENNReal.ofReal_add (by positivity) hε4.le,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlt
    have hm₁ := (le_max_left _ _).trans hm
    linarith
  · have h := F.edist_le_of_isHCenter (hτt n).le x₂ (y₂ n) m hz
    rw [edist_dist, edist_dist] at h
    have hlt : ENNReal.ofReal (dist x₂ z) ≤ ENNReal.ofReal (ε / 4) +
        ENNReal.ofReal (dist (y₂ n) m) + ENNReal.ofReal (ε / 4) :=
      h.trans (add_le_add (add_le_add hn₂.le le_rfl) (ENNReal.ofReal_le_ofReal hnsq.le))
    rw [← ENNReal.ofReal_add hε4.le dist_nonneg,
      ← ENNReal.ofReal_add (by positivity) hε4.le,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlt
    have hm₂ := (le_max_right _ _).trans hm
    rw [dist_comm] at hm₂
    rw [dist_comm]
    linarith

/-- At most one time of a flow has a nonempty slice while every later slice is empty. -/
theorem subsingleton_setOf_last_nonempty (F : MetricFlow.{u} I) :
    {t : I | Nonempty (F.Slice t) ∧ ∀ t' : I, t < t' → IsEmpty (F.Slice t')}.Subsingleton := by
  intro a ha b hb
  by_contra hab
  rcases lt_or_gt_of_ne hab with h | h
  · exact (ha.2 b h).false hb.1.some
  · exact (hb.2 a h).false ha.1.some

/-- **Journal Theorem 8.2**, countability clause: an `H`-concentrated metric flow of full support
over an interval, intrinsic on a dense set of times, is intrinsic at all but countably many
times. -/
theorem countable_not_isIntrinsicAt (F : MetricFlow.{u} I) (hI : I.OrdConnected) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (hsupp : ∀ s, F.sliceSupport s = univ) {S : Set I}
    (hS : Dense S) (hSint : ∀ s ∈ S, F.IsIntrinsicAt s) :
    {t : I | ¬ F.IsIntrinsicAt t}.Countable := by
  apply ((F.countable_not_isTimeContinuousAt_of_fullSupport hF hsupp).union
    (F.subsingleton_setOf_last_nonempty).countable).mono
  intro t ht
  by_cases hc : F.IsTimeContinuousAt t
  · right
    refine ⟨?_, fun t' htt' => ?_⟩
    · by_contra hne
      have : IsEmpty (F.Slice t) := not_nonempty_iff.1 hne
      exact ht (F.isIntrinsicAt_of_isEmpty t)
    · by_contra hne
      exact ht (F.isIntrinsicAt_of_isFutureContinuousAt hI hF hS hSint (hsupp t)
        (hc.future F t) ⟨t', htt', not_isEmpty_iff.1 hne⟩)
  · exact Or.inl hc

/-- **Journal Theorem 8.2**, main clause: an `H`-concentrated metric flow of full support over an
interval, intrinsic on a dense set of times, is almost always intrinsic. -/
theorem isAlmostAlwaysIntrinsic_of_dense (F : MetricFlow.{u} I) (hI : I.OrdConnected)
    {H : ℝ≥0} (hF : F.IsHConcentrated H) (hsupp : ∀ s, F.sliceSupport s = univ) {S : Set I}
    (hS : Dense S) (hSint : ∀ s ∈ S, F.IsIntrinsicAt s) : F.IsAlmostAlwaysIntrinsic :=
  isAlmostAlwaysIntrinsic_of_countable (F.countable_not_isIntrinsicAt hI hF hsupp hS hSint)

/-- **Journal Theorem 8.2**, final clause: a future continuous `H`-concentrated metric flow of
full support over an interval, intrinsic on a dense set of times, is intrinsic at every time that
precedes a time with a nonempty slice. -/
theorem isIntrinsicAt_of_isFutureContinuous (F : MetricFlow.{u} I) (hI : I.OrdConnected)
    {H : ℝ≥0} (hF : F.IsHConcentrated H) (hsupp : ∀ s, F.sliceSupport s = univ) {S : Set I}
    (hS : Dense S) (hSint : ∀ s ∈ S, F.IsIntrinsicAt s) (hc : F.IsFutureContinuous) {t : I}
    (hlater : ∃ t' : I, t < t' ∧ Nonempty (F.Slice t')) : F.IsIntrinsicAt t :=
  F.isIntrinsicAt_of_isFutureContinuousAt hI hF hS hSint (hsupp t) (hc t) hlater

end Bamler.MetricFlow
