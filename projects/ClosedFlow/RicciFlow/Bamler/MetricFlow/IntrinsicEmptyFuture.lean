/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Intrinsic

/-!
# The pointwise clause of journal Theorem 8.2 needs a later point

The pointwise clause of journal Theorem 8.2 (Bamler, Invent. Math. 233 (2023), p. 1236) asserts
that an `H`-concentrated metric flow of full support over an interval `I`, intrinsic on a dense
set of times, is intrinsic at every time `t ∈ I ∖ {sup I}` at which it is future continuous.
Metric flows may have empty slices, and when every slice after `t` is empty, future continuity
at `t` and full support (in the repository's convention `sliceSupport`, the whole slice when
there is no later point; the journal's support of `X_t` is then not well defined) hold
vacuously. This module gives a metric flow over `[0, 2]` with slices `{0}` before time `1`, the
two-point space `{0, 1}` at time `1`, and empty slices after time `1`
(`EmptyFuture.flow`). It is `0`-concentrated, of full support, intrinsic at every time except
`1`, future continuous at `1 < sup I = 2`, and not intrinsic at `1`
(`EmptyFuture.exists_not_isIntrinsicAt`). So the printed pointwise clause fails as stated, and
`MetricFlow.isIntrinsicAt_of_isFutureContinuousAt` requires a later time with a nonempty slice.
The flow is almost always intrinsic, as the almost-always clause of Theorem 8.2 asserts.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace Bamler.MetricFlow.EmptyFuture

/-- The carrier of the slice at time `t`: `{0}` before `1`, `{0, 1}` at `1`, empty after `1`. -/
def carrier (t : ℝ) : Set ℝ :=
  {p | t ≤ 1 ∧ (p = 0 ∨ (t = 1 ∧ p = 1))}

theorem carrier_subset (t : ℝ) : carrier t ⊆ {0, 1} := by
  rintro p ⟨-, rfl | ⟨-, rfl⟩⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

instance completeSpace_carrier (t : ℝ) : CompleteSpace (carrier t) :=
  (((toFinite {(0 : ℝ), 1}).subset (carrier_subset t)).isClosed).completeSpace_coe

/-- Away from time `1`, every point of a slice is `0`. -/
theorem val_eq_zero_of_ne {t : ℝ} (ht : t ≠ 1) (x : carrier t) : (x : ℝ) = 0 := by
  rcases x.2.2 with h | ⟨h, -⟩
  · exact h
  · exact absurd h ht

/-- The transition map from time `t` to a time `s ≤ t`: the identity at `s = t`, and the point
`0` otherwise. -/
def transition {s t : ℝ} (hst : s ≤ t) (x : carrier t) : carrier s :=
  ⟨if s = t then (x : ℝ) else 0, hst.trans x.2.1, by
    split_ifs with h
    · subst h
      exact x.2.2
    · exact Or.inl rfl⟩

theorem continuous_transition {s t : ℝ} (hst : s ≤ t) : Continuous (transition hst) :=
  (continuous_if_const _ (fun _ => continuous_subtype_val) fun _ => continuous_const).subtype_mk _

theorem transition_val_of_ne {s t : ℝ} (hst : s ≤ t) (h : s ≠ t) (x : carrier t) :
    (transition hst x : ℝ) = 0 := by
  simp [transition, h]

/-- The metric flow with an empty future: deterministic backward kernels along `transition`. -/
abbrev flow : MetricFlow.{0} (Icc (0 : ℝ) 2) where
  Slice t := carrier t
  metric _ := inferInstance
  complete _ := inferInstance
  separable _ := inferInstance
  measurableSpace _ := inferInstance
  borelSpace _ := inferInstance
  kernel s t hst := Kernel.deterministic (transition (Subtype.coe_le_coe.2 hst))
    (continuous_transition _).measurable
  markov _ _ _ := inferInstance
  kernel_refl t := by
    ext1 x
    rw [Kernel.deterministic_apply, Kernel.id_apply]
    congr 1
    exact Subtype.ext (by simp [transition])
  kernel_comp r s t hrs hst := by
    rw [Kernel.deterministic_comp_deterministic]
    ext1 x
    rw [Kernel.deterministic_apply, Kernel.deterministic_apply]
    congr 1
    apply Subtype.ext
    have h₁ : (r : ℝ) ≤ s := Subtype.coe_le_coe.2 hrs
    have h₂ : (s : ℝ) ≤ t := Subtype.coe_le_coe.2 hst
    simp only [Function.comp_apply, transition]
    by_cases hrt : (r : ℝ) = t
    · have hrs : (r : ℝ) = s := le_antisymm h₁ (hrt ▸ h₂)
      have hst' : (s : ℝ) = t := hrs ▸ hrt
      simp [hrs, hst']
    · by_cases hrs : (r : ℝ) = s
      · have hst' : (s : ℝ) ≠ t := fun h => hrt (hrs.trans h)
        simp [hrs, hst']
      · simp [hrs, hrt]
  gaussian_regularization s t hst T u hu _ _ := by
    left
    by_cases hne : Nonempty (carrier (t : ℝ))
    · obtain ⟨x₀⟩ := hne
      refine ⟨u (transition (Subtype.coe_le_coe.2 hst.le) x₀), fun x => ?_⟩
      rw [Kernel.deterministic_apply, integral_dirac' _ _ hu.stronglyMeasurable]
      congr 1
      apply Subtype.ext
      rw [transition_val_of_ne _ (Subtype.coe_lt_coe.2 hst).ne,
        transition_val_of_ne _ (Subtype.coe_lt_coe.2 hst).ne]
    · exact ⟨0, fun x => (hne ⟨x⟩).elim⟩

theorem flow_kernel (s t : Icc (0 : ℝ) 2) (hst : s ≤ t) (x : flow.Slice t) :
    flow.kernel s t hst x = Measure.dirac (transition (Subtype.coe_le_coe.2 hst) x) :=
  rfl

/-- The flow with an empty future is `0`-concentrated. -/
theorem isHConcentrated : flow.IsHConcentrated 0 := by
  intro s t hst x y
  rw [flow_kernel, flow_kernel, metricVariance_dirac_dirac]
  refine le_add_right (pow_le_pow_left₀ zero_le ?_ 2)
  rw [edist_dist, edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Subtype.dist_eq, Subtype.dist_eq]
  by_cases h : (s : ℝ) = t
  · simp [transition, h]
  · rw [transition_val_of_ne _ h, transition_val_of_ne _ h, dist_self]
    exact dist_nonneg

/-- The flow with an empty future has full support at every time. -/
theorem sliceSupport_eq_univ (s : Icc (0 : ℝ) 2) : flow.sliceSupport s = univ := by
  refine eq_univ_of_forall fun y => ?_
  simp only [sliceSupport, mem_iInter]
  intro t hst x
  have hs1 : (s : ℝ) ≠ 1 := by
    have h1 : (t : ℝ) ≤ 1 := x.2.1
    have h2 : (s : ℝ) < t := Subtype.coe_lt_coe.2 hst
    exact (h2.trans_le h1).ne
  have hy : y = transition (Subtype.coe_le_coe.2 hst.le) x := by
    apply Subtype.ext
    rw [transition_val_of_ne _ (Subtype.coe_lt_coe.2 hst).ne]
    exact val_eq_zero_of_ne hs1 y
  rw [flow_kernel s t hst.le x, ← hy, Measure.mem_support_iff_forall]
  intro U hU
  rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
  exact zero_lt_one

/-- The time `1`. -/
def one : Icc (0 : ℝ) 2 := ⟨1, by norm_num, by norm_num⟩

/-- The time `2`. -/
def two : Icc (0 : ℝ) 2 := ⟨2, by norm_num, le_rfl⟩

/-- The two-point slice at time `1` is not a length space. -/
theorem not_isIntrinsicAt_one : ¬ flow.IsIntrinsicAt one := by
  intro h'
  have h : IsLengthSpace (carrier 1) := h'
  let p₀ : carrier 1 := ⟨0, le_rfl, Or.inl rfl⟩
  let p₁ : carrier 1 := ⟨1, le_rfl, Or.inr ⟨rfl, rfl⟩⟩
  have hd : dist p₀ p₁ = 1 := by
    rw [Subtype.dist_eq, Real.dist_eq]
    norm_num [p₀, p₁]
  obtain ⟨z, hz⟩ := IsLengthSpace.exists_max_dist_le (X := carrier 1) h p₀ p₁
    (show (0 : ℝ) < 1 / 4 by norm_num)
  rw [hd] at hz
  rcases z.2.2 with hz0 | ⟨-, hz1⟩
  · have hzp : z = p₀ := Subtype.ext hz0
    rw [hzp, hd] at hz
    have := (le_max_right _ _).trans hz
    norm_num at this
  · have hzp : z = p₁ := Subtype.ext hz1
    rw [hzp, hd] at hz
    have := (le_max_left _ _).trans hz
    norm_num at this

/-- Away from time `1`, every slice is a length space: it has at most one point. -/
theorem isIntrinsicAt_of_ne {t : Icc (0 : ℝ) 2} (ht : (t : ℝ) ≠ 1) : flow.IsIntrinsicAt t := by
  have : Subsingleton (carrier (t : ℝ)) :=
    ⟨fun a b => Subtype.ext ((val_eq_zero_of_ne ht a).trans (val_eq_zero_of_ne ht b).symm)⟩
  exact isLengthSpace_of_subsingleton (X := carrier (t : ℝ))

/-- The times other than `1` are dense in `[0, 2]`. -/
theorem dense_ne_one : Dense {t : Icc (0 : ℝ) 2 | (t : ℝ) ≠ 1} := by
  rw [Metric.dense_iff]
  intro t r hr
  by_cases ht : (t : ℝ) = 1
  · set δ := min (r / 2) (1 / 2) with hδ
    have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
    have hδr : δ < r := (min_le_left _ _).trans_lt (by linarith)
    refine ⟨⟨1 - δ, by linarith, by linarith⟩, ?_, ?_⟩
    · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, ht]
      simp only [sub_sub_cancel_left, abs_neg, abs_of_pos hδ0]
      exact hδr
    · change (1 - δ : ℝ) ≠ 1
      linarith
  · exact ⟨t, Metric.mem_ball_self hr, ht⟩

/-- The flow with an empty future is future continuous at time `1`: every conjugate heat flow on
a set of times at or after `1` lives only at time `1`, since later slices are empty. -/
theorem isFutureContinuousAt_one : flow.IsFutureContinuousAt one := by
  intro J hJI h₀ μ _
  have hJ1 : ∀ r : J, (r : ℝ) = 1 := by
    intro r
    have hr1 : (1 : ℝ) ≤ r := (hJI r.2).2
    obtain ⟨x⟩ := (μ.probability r).nonempty
    have hrle : (r : ℝ) ≤ 1 := x.2.1
    linarith
  exact (continuous_of_const fun a b => by
    rw [Subtype.ext ((hJ1 a).trans (hJ1 b).symm)]).continuousAt

/-- **The printed pointwise clause of journal Theorem 8.2 fails without a later point.** The flow
with an empty future over `[0, 2]` is `0`-concentrated, of full support, intrinsic on the dense
set of times other than `1`, and future continuous at `1 < 2`, yet not intrinsic at `1`; no later
time has a nonempty slice. -/
theorem exists_not_isIntrinsicAt :
    ∃ (F : MetricFlow.{0} (Icc (0 : ℝ) 2)) (t : Icc (0 : ℝ) 2),
      F.IsHConcentrated 0 ∧ (∀ s, F.sliceSupport s = univ) ∧
      (∃ S : Set (Icc (0 : ℝ) 2), Dense S ∧ ∀ s ∈ S, F.IsIntrinsicAt s) ∧
      (∃ t' : Icc (0 : ℝ) 2, t < t') ∧ F.IsFutureContinuousAt t ∧ ¬ F.IsIntrinsicAt t ∧
      ¬ ∃ t' : Icc (0 : ℝ) 2, t < t' ∧ Nonempty (F.Slice t') := by
  refine ⟨flow, one, isHConcentrated, sliceSupport_eq_univ,
    ⟨_, dense_ne_one, fun s hs => isIntrinsicAt_of_ne hs⟩, ⟨two, ?_⟩, isFutureContinuousAt_one,
    not_isIntrinsicAt_one, ?_⟩
  · change (1 : ℝ) < 2
    norm_num
  · rintro ⟨t', ht', ⟨x⟩⟩
    have h1 : (t' : ℝ) ≤ 1 := x.2.1
    have h2 : (1 : ℝ) < t' := ht'
    linarith

/-- The flow with an empty future is almost always intrinsic: its only non-intrinsic time is
`1`. -/
theorem isAlmostAlwaysIntrinsic : flow.IsAlmostAlwaysIntrinsic := by
  refine isAlmostAlwaysIntrinsic_of_countable ((countable_singleton one).mono fun t ht => ?_)
  by_contra hne
  exact ht (isIntrinsicAt_of_ne fun h => hne (Subtype.ext h))

end Bamler.MetricFlow.EmptyFuture
