/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.StarDimensionExamples
import RicciFlow.Bamler.MetricFlow.Concentration
import RicciFlow.MeasureTheory.MetricVariance.FirstMoment
/-! # The exact range of `dim_H* ≤ dim_M*`

Bamler journal Definition 3.31 and the inequality `dim_H* S ≤ dim_M* S` stated after it.
`starHausdorffDim_le_starMinkowskiDim` proves it for sets covered by countably many defined
neighbourhoods (`IsStarSigmaBounded`). This file determines when the inequality holds.

* A set of finite star-Hausdorff dimension is sigma-bounded: a countable cover by defined
  P-star balls is a countable cover by defined neighbourhoods
  (`isStarSigmaBounded_of_starHausdorffDim_ne_top`). So a set that is not sigma-bounded has
  `dim_H* = ∞`, and the inequality holds exactly for sigma-bounded sets and for sets with
  `dim_M* = ∞` (`starHausdorffDim_le_starMinkowskiDim_iff`).
* If every backward kernel row has finite first moment (`HasFiniteKernelFirstMoments`), every
  set of space-time is sigma-bounded (`isStarSigmaBounded_of_hasFiniteKernelFirstMoments`), so
  the inequality holds for every set. This applies to every `H`-concentrated flow
  (`IsHConcentrated.starHausdorffDim_le_starMinkowskiDim`), with an arbitrary time set.
* An uncountable set meeting every defined neighbourhood in a finite set is not sigma-bounded
  and has `dim_M* = 0` when its points admit all small balls
  (`not_isStarSigmaBounded_of_countable_inter`, `starMinkowskiDim_eq_zero_of_finite_inter`).
  `StarDimensionCounterexample` builds a metric flow with such a set, so for general metric
  flows the sigma-boundedness hypothesis cannot be dropped.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set Filter
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-! ### Sigma-bounded sets -/

/-- The union of two sigma-bounded sets is sigma-bounded. -/
theorem IsStarSigmaBounded.union {S T : Set F.SpaceTime} (hS : F.IsStarSigmaBounded S)
    (hT : F.IsStarSigmaBounded T) : F.IsStarSigmaBounded (S ∪ T) := by
  obtain ⟨Q, hQ, hb, hcov⟩ := hS
  obtain ⟨Q', hQ', hb', hcov'⟩ := hT
  refine ⟨Q ∪ Q', hQ.union hQ', fun P hP => hP.elim (hb P) (hb' P), ?_⟩
  rw [sUnion_union]
  exact union_subset_union hcov hcov'

/-- A total P-star ball lies in one defined neighbourhood. -/
theorem isStarBounded_starBall (x : F.SpaceTime) (r : ℝ≥0) : F.IsStarBounded (F.starBall x r) := by
  by_cases hb : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I
  · exact ⟨x, r, r ^ 2, r ^ 2, hb, (starBall_eq_parabolicBall hb).subset⟩
  · rw [starBall_eq_empty hb]
    exact ⟨x, 0, 0, 0, by simp, empty_subset _⟩

/-- A set with a countable cover by defined P-star balls is sigma-bounded. -/
theorem isStarSigmaBounded_of_subset_biUnion_starBall {S : Set F.SpaceTime}
    {C : Set (F.SpaceTime × ℝ≥0)} (hC : C.Countable) (hS : S ⊆ ⋃ p ∈ C, F.starBall p.1 p.2) :
    F.IsStarSigmaBounded S := by
  refine ⟨(fun p : F.SpaceTime × ℝ≥0 => F.starBall p.1 p.2) '' C, hC.image _, ?_, ?_⟩
  · rintro _ ⟨p, -, rfl⟩
    exact isStarBounded_starBall p.1 p.2
  · intro y hy
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 (hS hy)
    exact mem_sUnion.2 ⟨_, mem_image_of_mem _ hp, hyp⟩

/-- A set of finite star-Hausdorff content at some scale is sigma-bounded: the content is an
infimum over countable covers by defined balls, and it is `∞` when there is no such cover. -/
theorem isStarSigmaBounded_of_starHausdorffContent_ne_top {d δ : ℝ≥0} {S : Set F.SpaceTime}
    (h : F.starHausdorffContent d δ S ≠ ∞) : F.IsStarSigmaBounded S := by
  rw [starHausdorffContent_eq_iInf, ← lt_top_iff_ne_top] at h
  obtain ⟨C, h⟩ := iInf_lt_iff.1 h
  obtain ⟨hC, h⟩ := iInf_lt_iff.1 h
  obtain ⟨-, h⟩ := iInf_lt_iff.1 h
  obtain ⟨hS, -⟩ := iInf_lt_iff.1 h
  exact isStarSigmaBounded_of_subset_biUnion_starBall hC hS

/-- A set of finite star-Hausdorff measure in some dimension is sigma-bounded. -/
theorem isStarSigmaBounded_of_starHausdorffMeasure_ne_top {d : ℝ≥0} {S : Set F.SpaceTime}
    (h : F.starHausdorffMeasure d S ≠ ∞) : F.IsStarSigmaBounded S :=
  isStarSigmaBounded_of_starHausdorffContent_ne_top (d := d) (δ := 1)
    (ne_top_of_le_ne_top h (starHausdorffContent_le_starHausdorffMeasure d one_pos S))

/-- A set of finite star-Hausdorff dimension is sigma-bounded. -/
theorem isStarSigmaBounded_of_starHausdorffDim_ne_top {S : Set F.SpaceTime}
    (h : F.starHausdorffDim S ≠ ∞) : F.IsStarSigmaBounded S := by
  rw [← lt_top_iff_ne_top, starHausdorffDim] at h
  obtain ⟨d, h⟩ := iInf_lt_iff.1 h
  obtain ⟨hd, -⟩ := iInf_lt_iff.1 h
  exact isStarSigmaBounded_of_starHausdorffMeasure_ne_top hd.ne

/-- A set that is not sigma-bounded has infinite star-Hausdorff dimension. -/
theorem starHausdorffDim_eq_top_of_not_isStarSigmaBounded {S : Set F.SpaceTime}
    (h : ¬F.IsStarSigmaBounded S) : F.starHausdorffDim S = ∞ := by
  by_contra hne
  exact h (isStarSigmaBounded_of_starHausdorffDim_ne_top hne)

/-- **The exact range of Bamler's inequality.** `dim_H* S ≤ dim_M* S` holds exactly when `S` is
sigma-bounded or `dim_M* S = ∞`. -/
theorem starHausdorffDim_le_starMinkowskiDim_iff {S : Set F.SpaceTime} :
    F.starHausdorffDim S ≤ F.starMinkowskiDim S ↔
      F.IsStarSigmaBounded S ∨ F.starMinkowskiDim S = ∞ := by
  refine ⟨fun h => ?_, fun h => h.elim starHausdorffDim_le_starMinkowskiDim fun h => h ▸ le_top⟩
  by_cases hS : F.IsStarSigmaBounded S
  · exact Or.inl hS
  · rw [starHausdorffDim_eq_top_of_not_isStarSigmaBounded hS, top_le_iff] at h
    exact Or.inr h

/-- Bamler's inequality fails exactly for the sets that are not sigma-bounded and have finite
star-Minkowski dimension. -/
theorem starMinkowskiDim_lt_starHausdorffDim_iff {S : Set F.SpaceTime} :
    F.starMinkowskiDim S < F.starHausdorffDim S ↔
      ¬F.IsStarSigmaBounded S ∧ F.starMinkowskiDim S < ∞ := by
  rw [← not_le, starHausdorffDim_le_starMinkowskiDim_iff, not_or, lt_top_iff_ne_top]

/-! ### Uncountable sets that meet every neighbourhood in a finite set -/

/-- An uncountable set meeting every defined neighbourhood in a countable set is not
sigma-bounded. -/
theorem not_isStarSigmaBounded_of_countable_inter {S : Set F.SpaceTime} (hS : ¬S.Countable)
    (h : ∀ (x : F.SpaceTime) (A Tm Tp : ℝ≥0) (hb : (x.time : ℝ) - Tm ∈ I),
      (S ∩ F.parabolicNeighborhood x A Tm Tp hb).Countable) :
    ¬F.IsStarSigmaBounded S := by
  rintro ⟨Q, hQ, hbdd, hcov⟩
  have hsub : S ⊆ ⋃ P ∈ Q, S ∩ P := fun y hy => by
    obtain ⟨P, hP, hyP⟩ := mem_sUnion.1 (hcov hy)
    exact mem_iUnion₂.2 ⟨P, hP, hy, hyP⟩
  refine hS ((hQ.biUnion fun P hP => ?_).mono hsub)
  obtain ⟨x, A, Tm, Tp, hb, hP'⟩ := hbdd P hP
  exact (h x A Tm Tp hb).mono (inter_subset_inter_right S hP')

/-- A set meeting every defined neighbourhood in a finite set has star-Minkowski dimension
zero, provided all small P-star balls about its points are defined. -/
theorem starMinkowskiDim_eq_zero_of_finite_inter {S : Set F.SpaceTime}
    (h : ∀ (x : F.SpaceTime) (A Tm Tp : ℝ≥0) (hb : (x.time : ℝ) - Tm ∈ I),
      (S ∩ F.parabolicNeighborhood x A Tm Tp hb).Finite)
    (hroom : ∀ x ∈ S, ∀ᶠ r in 𝓝[>] (0 : ℝ≥0), (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I) :
    F.starMinkowskiDim S = 0 := by
  refine nonpos_iff_eq_zero.1 ?_
  unfold starMinkowskiDim
  refine iSup_le fun x => iSup_le fun A => iSup_le fun Tm => iSup_le fun Tp =>
    iSup_le fun hb => ?_
  refine (limsup_starMinkowskiRatio_le_starMinkowskiDim inter_subset_right).trans_eq ?_
  exact starMinkowskiDim_eq_zero_of_finite (h x A Tm Tp hb) fun y hy => hroom y hy.1

/-! ### Finite first moments of kernel rows -/

/-- Every backward kernel row has finite first moment about every point of the earlier slice.
This holds for every `H`-concentrated flow (`IsHConcentrated.hasFiniteKernelFirstMoments`). -/
def HasFiniteKernelFirstMoments (F : MetricFlow.{u} I) : Prop :=
  ∀ (s t : I) (hst : s ≤ t) (x : F.Slice s) (y : F.Slice t),
    ∫⁻ z, edist x z ∂(F.kernel s t hst y) ≠ ∞

/-- The transport cost of the conjugate heat kernels at a base time equal to the time of the
first point is the first moment of the second row about the first point. -/
private theorem wassersteinOnePrimal_kernelProbability_of_eq {x y : F.SpaceTime} (s : I)
    (hs : s = x.time) (hsx : s ≤ x.time) (hsy : s ≤ y.time) (hxy : x.time ≤ y.time) :
    wassersteinOnePrimal (F.kernelProbability s x.time hsx x.point)
        (F.kernelProbability s y.time hsy y.point) =
      ∫⁻ z, edist x.point z ∂(F.kernel x.time y.time hxy y.point) := by
  subst hs
  have hd : F.kernelProbability x.time x.time hsx x.point =
      (Measure.dirac x.point).toProbabilityMeasure := by
    apply Subtype.ext
    change F.kernel x.time x.time hsx x.point = Measure.dirac x.point
    rw [F.kernel_refl, ProbabilityTheory.Kernel.id_apply]
  rw [hd, wassersteinOnePrimal_dirac]
  rfl

/-- A point at a later time with a small first moment about `x` lies in the zero-backward-time
neighbourhood of `x`. -/
private theorem mem_parabolicNeighborhood_zero_of_lintegral_lt {x y : F.SpaceTime}
    {A Tp : ℝ≥0} (hb : (x.time : ℝ) - (0 : ℝ≥0) ∈ I) (hxy : x.time ≤ y.time)
    (hup : (y.time : ℝ) ≤ x.time + Tp)
    (hA : ∫⁻ z, edist x.point z ∂(F.kernel x.time y.time hxy y.point) < A) :
    y ∈ F.parabolicNeighborhood x A 0 Tp hb := by
  have hs : (⟨(x.time : ℝ) - (0 : ℝ≥0), hb⟩ : I) = x.time := Subtype.ext (by simp)
  have hsx : (⟨(x.time : ℝ) - (0 : ℝ≥0), hb⟩ : I) ≤ x.time := hs.le
  have hsy : (⟨(x.time : ℝ) - (0 : ℝ≥0), hb⟩ : I) ≤ y.time := hs.le.trans hxy
  refine ⟨hsy, hup, ?_⟩
  rw [wassersteinOnePrimal_kernelProbability_of_eq _ hs hsx hsy hxy]
  exact hA

/-- With finite kernel first moments, the points at or after a given time form a
sigma-bounded set: they are covered by the zero-backward-time neighbourhoods of one point at
that time. -/
theorem isStarSigmaBounded_setOf_le_time (hF : F.HasFiniteKernelFirstMoments) (s : I) :
    F.IsStarSigmaBounded {y : F.SpaceTime | s ≤ y.time} := by
  rcases isEmpty_or_nonempty (F.Slice s) with hs | ⟨⟨x₀⟩⟩
  · refine (isStarSigmaBounded_of_countable countable_empty).mono fun y hy => ?_
    have := nonempty_of_isProbabilityMeasure (F.kernel s y.time hy y.point)
    exact (IsEmpty.false (Classical.choice this)).elim
  let x : F.SpaceTime := ⟨s, x₀⟩
  have hb : (x.time : ℝ) - (0 : ℝ≥0) ∈ I := by simp [x]
  refine ⟨range fun nm : ℕ × ℕ => F.parabolicNeighborhood x nm.1 0 nm.2 hb,
    countable_range _, ?_, fun y hy => ?_⟩
  · rintro _ ⟨nm, rfl⟩
    exact ⟨x, nm.1, 0, nm.2, hb, subset_rfl⟩
  · have hy' : x.time ≤ y.time := hy
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hF s y.time hy' x₀ y.point)
    obtain ⟨m, hm⟩ := exists_nat_ge ((y.time : ℝ) - s)
    refine mem_sUnion.2 ⟨_, mem_range_self (n, m), ?_⟩
    refine mem_parabolicNeighborhood_zero_of_lintegral_lt hb hy' ?_ ?_
    · change (y.time : ℝ) ≤ s + ((m : ℝ≥0) : ℝ)
      push_cast
      linarith
    · exact_mod_cast hn

/-- With finite kernel first moments, the whole space-time is sigma-bounded, for an arbitrary
time set. A point at a time with an earlier time is covered from a time of a countable dense
subset of the times; the slice of a least time is sigma-bounded by itself. -/
theorem isStarSigmaBounded_univ (hF : F.HasFiniteKernelFirstMoments) :
    F.IsStarSigmaBounded (univ : Set F.SpaceTime) := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense I
  have hLc : {t : I | ∀ s : I, t ≤ s}.Countable :=
    Subsingleton.countable fun t ht t' ht' => le_antisymm (ht t') (ht' t)
  refine ((isStarSigmaBounded_biUnion hDc fun s _ => isStarSigmaBounded_setOf_le_time hF s).union
    (isStarSigmaBounded_biUnion hLc fun t _ => isStarSigmaBounded_slice t)).mono fun y _ => ?_
  by_cases h : ∃ s : I, s < y.time
  · have hopen : IsOpen {s : I | (s : ℝ) < y.time} :=
      continuous_subtype_val.isOpen_preimage _ isOpen_Iio
    obtain ⟨s, hs⟩ := h
    obtain ⟨d, hdD, hd⟩ := hD.exists_mem_open hopen ⟨s, hs⟩
    exact Or.inl (mem_iUnion₂.2 ⟨d, hdD, le_of_lt (show d < y.time from hd)⟩)
  · simp only [not_exists, not_lt] at h
    exact Or.inr (mem_iUnion₂.2 ⟨y.time, h, rfl⟩)

/-- With finite kernel first moments, every set of space-time is sigma-bounded. -/
theorem isStarSigmaBounded_of_hasFiniteKernelFirstMoments (hF : F.HasFiniteKernelFirstMoments)
    (S : Set F.SpaceTime) : F.IsStarSigmaBounded S :=
  (isStarSigmaBounded_univ hF).mono (subset_univ S)

/-- **Bamler's inequality for every set** of a flow whose kernel rows have finite first
moments. -/
theorem starHausdorffDim_le_starMinkowskiDim_of_hasFiniteKernelFirstMoments
    (hF : F.HasFiniteKernelFirstMoments) (S : Set F.SpaceTime) :
    F.starHausdorffDim S ≤ F.starMinkowskiDim S :=
  starHausdorffDim_le_starMinkowskiDim (isStarSigmaBounded_of_hasFiniteKernelFirstMoments hF S)

/-- The kernel rows of an `H`-concentrated flow have finite variance, hence finite first
moments. -/
theorem IsHConcentrated.hasFiniteKernelFirstMoments {H : ℝ≥0} (hF : F.IsHConcentrated H) :
    F.HasFiniteKernelFirstMoments := by
  intro s t hst x y
  have hv : metricVariance (F.kernel s t hst y) (F.kernel s t hst y) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (hF s t hst y y)
    rw [edist_self]
    exact ENNReal.add_ne_top.2 ⟨by simp, ENNReal.ofReal_ne_top⟩
  simpa only [edist_comm] using lintegral_edist_ne_top_of_metricVariance_self_ne_top _ hv x

/-- Every set of space-time of an `H`-concentrated flow is sigma-bounded, for an arbitrary
time set. -/
theorem IsHConcentrated.isStarSigmaBounded {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (S : Set F.SpaceTime) : F.IsStarSigmaBounded S :=
  isStarSigmaBounded_of_hasFiniteKernelFirstMoments hF.hasFiniteKernelFirstMoments S

/-- **Bamler's inequality `dim_H* S ≤ dim_M* S` for every set of an `H`-concentrated flow**,
with no sigma-boundedness hypothesis. -/
theorem IsHConcentrated.starHausdorffDim_le_starMinkowskiDim {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (S : Set F.SpaceTime) :
    F.starHausdorffDim S ≤ F.starMinkowskiDim S :=
  starHausdorffDim_le_starMinkowskiDim_of_hasFiniteKernelFirstMoments
    hF.hasFiniteKernelFirstMoments S

end Bamler.MetricFlow
