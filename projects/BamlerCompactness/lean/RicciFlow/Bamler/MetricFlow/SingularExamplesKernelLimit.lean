/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SingularBranch
import RicciFlow.Bamler.MetricFlow.KernelFlowCompactness
import RicciFlow.Bamler.MetricFlow.KernelFlowCompactnessExamples
import RicciFlow.Bamler.MetricFlow.TwoPointFlowMoments
import RicciFlow.Bamler.MetricFlow.TwoPointFlowBounds
import RicciFlow.Bamler.MetricFlow.ConjugateFlowWeakConvergence
import RicciFlow.MeasureTheory.WassersteinOne.MeanDistance
import RicciFlow.MeasureTheory.Measure.SupportSingleton

/-!
# An abstract analogue of journal Remark 6.21: a limit that is not a conjugate heat kernel

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Remark 6.21
(arXiv 2008.09298v2, the remark after `Thm_compactness_sequence_pts`), on Theorem 6.20.

The journal's remark: the limit conjugate heat flow of Theorem 6.20 need not be a conjugate heat
kernel. Its example is a branch `𝓜'` of a singular Ricci flow from `S³` with a neckpinch at
time `T`, one component being chosen after the neckpinch; the points `x_∞(-τᵢ)` approach a point
`x_∞` of the discarded component, the flows are the constant sequence in the trivial
correspondence, and the limit is the conjugate heat kernel based at `x_∞`, which is not a
conjugate heat kernel of the branch.

**This is an abstract analogue, not the journal's geometric example** (singular Ricci flows are
absent from the repository). It keeps the mechanism, a branch that discards a point at the final
time, in the simplest metric flow with genuine diffusion:

* `G` is the `100`-concentrated two-point flow `X_{100,2}` of journal Example 3.50 over `[0, 1]`.
* `B` is its branch (`SingularBranch`) keeping both points before time `1` and only `plus` at
  time `1`; `minus` at time `1` is the discarded point `x_∞`. `B` is a `100`-concentrated metric
  flow and `P` is the metric flow pair of `B` with the conjugate heat kernel of `plus` at time `1`.
  The branch condition `isBackwardInvariant_branchSet` holds trivially: the discarded point
  exists only at the final time, and every strictly backward kernel lands before it, where the
  branch keeps both points. It is not exercised non-trivially here.
* The points `xₙ = minus` at the times `1 - 1/(n+2) ↗ 1` stay within transport distance `2` of
  the conjugate flow, so journal Theorem 6.20 applies to the constant sequence of `P` in the
  trivial correspondence with the actual limit time `1`
  (`exists_kernelFlowFrom_limit_ne_kernelFlowFrom`, the assembled Remark 6.21).

`limit_ne_kernelFlowFrom`: for EVERY index map `κ` and EVERY conjugate heat flow `μ` on the open
past of `1` satisfying the conclusion (6.30) of Theorem 6.20 along `κ`, `μ` is not the conjugate
heat kernel of any point of `B` at any time (a point at a time `T' < 1` has no kernel on all of
`[0, 1)`, so only `T' = 1` is possible, where the only point is `plus`). So the limit provided by
Theorem 6.20, which exists here, is never a conjugate heat kernel.
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter Metric
open scoped ENNReal NNReal Topology BoundedContinuousFunction

noncomputable section

namespace Bamler.MetricFlow.KernelLimitAnalogue

open Bamler Bamler.MetricFlow Bamler.TwoPointFlow Bamler.MetricFlow.Correspondence
open Bamler.MetricFlowPair

/-- The time interval `[0, 1]`. -/
abbrev Itime : Set ℝ := Icc (0 : ℝ) 1

/-- The two-point slice `{-1, 1}` at distance two. -/
abbrev Y := TwoPointFlow.Slice (2 : ℝ)

/-- The unbranched flow: the two-point flow `X_{100,2}` over `[0, 1]`. -/
abbrev G : MetricFlow.{0} Itime :=
  MetricFlow.twoPoint 100 2 constantCondition_hundred (by norm_num : (0 : ℝ) < 2) Itime

/-- The retained point `plus` at every time. -/
def base (t : Itime) : G.Slice t := plus 2

/-- The branch slices: both points before time `1`, only `plus` at time `1`. -/
abbrev branchSet : ∀ t : Itime, Set (G.Slice t) := pointedSliceSet (F := G) base (Iio 1)

/-- Every backward kernel of `G` lands before time `1`, where the branch keeps everything. -/
theorem isBackwardInvariant_branchSet : G.IsBackwardInvariant branchSet :=
  fun s t hst _ _ => Eventually.of_forall fun _ =>
    Or.inl (mem_Iio.mpr (lt_of_lt_of_le (show (s : ℝ) < t from hst) t.2.2))

/-- **The branch** `𝓜'` (abstract analogue): `G` with the point `minus` discarded at time `1`. -/
abbrev B : MetricFlow.{0} Itime :=
  G.branchFlow branchSet (isClosed_pointedSliceSet (F := G) base _) isBackwardInvariant_branchSet

/-- The final time `1`. -/
def T : Itime := ⟨1, by norm_num, le_rfl⟩

/-- The point `plus` of the final slice, its only point. -/
def survivor : B.Slice T := ⟨plus 2, Or.inr rfl⟩

/-- A point of the full two-point slice before time `1`. -/
def pt {t : Itime} (ht : (t : ℝ) < 1) (y : Y) : B.Slice t := ⟨y, Or.inl ht⟩

/-- The branch is `100`-concentrated. -/
theorem B_isHConcentrated : B.IsHConcentrated 100 :=
  (twoPoint_isHConcentrated_of_le (by norm_num)).branchFlow

/-- Branch kernels of singletons are the kernels of `G`. -/
private theorem B_kernel_singleton (s t : Itime) (hst : s ≤ t) (x : B.Slice t) (y : B.Slice s) :
    B.kernel s t hst x {y} = G.kernel s t hst x.val {y.val} := by
  have hpre : (Subtype.val ⁻¹' {y.val} : Set (B.Slice s)) = {y} := by
    ext z
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [← hpre]
  exact G.branchFlow_kernel_apply _ _ _ s t hst x (measurableSet_singleton _)

/-- Every time is at most the final time. -/
private theorem le_T (s : Itime) : s ≤ T := (mem_Icc.mp s.2).2

/-- The distinguished conjugate heat flow: the conjugate heat kernel of `plus` at time `1`. -/
def ν : B.ConjugateHeatFlow :=
  B.conjugateHeatFlowOfTerminal T le_T
    (Measure.dirac survivor).toProbabilityMeasure

private theorem ν_probability (s : Itime) :
    (ν.probability s : Measure (B.Slice s)) =
      B.kernel s T (le_T s) survivor := by
  change B.kernel s T _ ∘ₘ Measure.dirac survivor = _
  exact Measure.dirac_bind (B.kernel s T _).measurable survivor

/-- The distinguished conjugate heat flow has full support at every time. -/
theorem ν_support (s : Itime) : (ν.probability s : Measure (B.Slice s)).support = univ := by
  rw [ν_probability]
  apply Measure.support_eq_univ_of_singleton_pos
  intro y
  rcases eq_or_lt_of_le (show (s : ℝ) ≤ 1 from (mem_Icc.mp s.2).2) with h | h
  · have hs : s = T := Subtype.ext h
    subst hs
    have hy : y = survivor := Subtype.ext (y.property.resolve_left (lt_irrefl (1 : ℝ)))
    rw [hy, B.kernel_refl, Kernel.id_apply, Measure.dirac_apply_of_mem (mem_singleton _)]
    exact one_pos
  · rw [B_kernel_singleton]
    exact twoPoint_kernel_apply_pos (show s < T from h) _ _

/-- **The metric flow pair** of the branch with the conjugate heat kernel of `plus` at time
`1`. -/
def P : MetricFlowPair.{0} Itime := MetricFlowPair.ofConjugateHeatFlow B ν ν_support

/-- The times `1 - 1/(n+2) ↗ 1`. -/
def tn (n : ℕ) : Itime :=
  ⟨1 - 1 / ((n : ℝ) + 2), by
    have h : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have := n.cast_nonneg (α := ℝ)
      linarith
    have h' : 0 < 1 / ((n : ℝ) + 2) := by positivity
    exact ⟨by linarith, by linarith⟩⟩

private theorem tn_lt_one (n : ℕ) : (tn n : ℝ) < 1 := by
  change 1 - 1 / ((n : ℝ) + 2) < 1
  have : 0 < 1 / ((n : ℝ) + 2) := by positivity
  linarith

private theorem half_le_tn (n : ℕ) : 1 / 2 ≤ (tn n : ℝ) := by
  change 1 / 2 ≤ 1 - 1 / ((n : ℝ) + 2)
  have h : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have := n.cast_nonneg (α := ℝ)
    linarith
  linarith

/-- The times of the points, with limit time `1`. -/
def tt (o : Option ℕ) : P.times := o.elim T tn

/-- The points `xₙ = minus` at the times `1 - 1/(n+2)`: they approach the discarded point. -/
def xn (n : ℕ) : P.flow.Slice (tt (some n)) := pt (tn_lt_one n) (minus 2)

theorem tendsto_tn : Tendsto (fun n => (tt (some n) : ℝ)) atTop (𝓝 (tt none : ℝ)) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat :
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have := h.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring_nf
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub h2
  rw [sub_zero] at h3
  exact h3

/-- Every point is within transport distance `2` of the distinguished conjugate flow. -/
theorem xn_transport_le (n : ℕ) :
    wassersteinOnePrimal (Measure.dirac (xn n)).toProbabilityMeasure
      (P.conjugate.probability (tt (some n))) ≤ ENNReal.ofReal 2 := by
  have hb : ∀ x y : P.flow.Slice (tt (some n)), edist x y ≤ ENNReal.ofReal 2 :=
    fun x y => TwoPointFlow.edist_le (by norm_num) x.val y.val
  refine (wassersteinOnePrimal_le_metricMeanDistance _ _).trans ?_
  unfold metricMeanDistance
  refine le_trans (lintegral_mono fun x => lintegral_mono fun y => hb x y) ?_
  simp

/-! ### The non-kernel property -/

/-- Integrating the distance to `plus` against a strictly backward branch kernel. -/
private theorem integral_dist_plus (s t : Itime) (hst : s ≤ t) (x : B.Slice t) :
    ∫ z, dist z.val (plus 2) ∂(B.kernel s t hst x) =
      weight 100 2 ((t : ℝ) - s) * dist x.val (plus 2) +
        (1 - weight 100 2 ((t : ℝ) - s)) * dist (swap x.val) (plus 2) := by
  have hm := MeasurableEmbedding.subtype_coe
    (isClosed_pointedSliceSet (F := G) base (Iio 1) s).measurableSet
  calc ∫ z, dist z.val (plus 2) ∂(B.kernel s t hst x)
      = ∫ y, dist y (plus 2) ∂((B.kernel s t hst x).map Subtype.val) :=
        (hm.integral_map (fun y : Y => dist y (plus 2))).symm
    _ = ∫ y, dist y (plus 2) ∂(G.kernel s t hst x.val) :=
        congrArg (fun m : Measure Y => ∫ y, dist y (plus 2) ∂m)
          (G.branchFlow_map_kernel _ _ _ s t hst x)
    _ = _ := integral_kernel (by norm_num) (sub_nonneg.mpr hst) x.val _

/-- The test function `z ↦ d(z, plus)` on a branch slice. -/
private def distPlus (t : Itime) : B.Slice t →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => dist z.val (plus 2), (continuous_subtype_val.dist continuous_const)⟩ 4
    (fun z w => by
      have h1 := TwoPointFlow.dist_le (by norm_num) z.val (plus 2)
      have h2 := TwoPointFlow.dist_le (by norm_num) w.val (plus 2)
      change dist (dist z.val (plus 2)) (dist w.val (plus 2)) ≤ 4
      rw [Real.dist_eq]
      have := dist_nonneg (x := z.val) (y := plus 2)
      have := dist_nonneg (x := w.val) (y := plus 2)
      rw [abs_le]
      constructor <;> linarith)

private theorem distPlus_apply (t : Itime) (z : B.Slice t) :
    distPlus t z = dist z.val (plus 2) := rfl

private theorem lipschitzWith_distPlus (t : Itime) : LipschitzWith 1 (distPlus t) :=
  LipschitzWith.of_dist_le_mul fun z w => by
    rw [NNReal.coe_one, one_mul, distPlus_apply, distPlus_apply, Real.dist_eq]
    exact abs_dist_sub_le z.val w.val (plus 2)

/-- **The limit of journal Theorem 6.20 for this branch is never a conjugate heat kernel**
(abstract analogue of journal Remark 6.21). Let `κ` be any index map (no monotonicity is used)
and let `μ`, a conjugate heat flow on the open past `[0, 1)` of the limit time, be a limit of the
conjugate heat kernels of the points `x_{κ k}` in the sense (6.30) of journal Theorem 6.20, for
the constant sequence of `P` in its trivial correspondence. Then `μ` is not the conjugate heat
kernel `kernelFlowFrom` of any point `y` of `B` at any time `T'` lying after all of `[0, 1)`. -/
theorem limit_ne_kernelFlowFrom (κ : ℕ → ℕ)
    (μ : (P.flow.restrict (inter_subset_left :
      P.times ∩ Iio ((tt none : P.times) : ℝ) ⊆ P.times)).ConjugateHeatFlow)
    (hconv : ConjugateFlowConvergesWithinOnCompacts
      (((constant P.flow Unit).reindex fun _ : Option ℕ => ()).reindex (Option.map κ))
      (fun o => P.times ∩ Iio ((tt (o.map κ) : P.times) : ℝ)) (fun _ => inter_subset_left)
      (fun o => match o with
        | none => μ
        | some k => kernelFlowFrom P.flow (tt (some (κ k))) (xn (κ k))
            inter_subset_left fun _ hs => hs.2.le)
      P.times)
    (T' : P.times) (y : P.flow.Slice T')
    (hle : ∀ s ∈ P.times ∩ Iio ((tt none : P.times) : ℝ), s ≤ T') :
    μ ≠ kernelFlowFrom P.flow T' y inter_subset_left hle := by
  intro hμ
  -- The time `T'` is `1`, and `y` is the survivor `plus`.
  have hT'I : (T' : ℝ) ∈ Icc (0 : ℝ) 1 := T'.2
  have hT'1 : (T' : ℝ) = 1 := by
    refine le_antisymm hT'I.2 (not_lt.mp fun hlt => ?_)
    have hmem : ((T' : ℝ) + 1) / 2 ∈ P.times ∩ Iio ((tt none : P.times) : ℝ) :=
      ⟨show ((T' : ℝ) + 1) / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hT'I.1], by linarith⟩,
        show ((T' : ℝ) + 1) / 2 < 1 by linarith⟩
    have := hle _ hmem
    have h' : ((T' : ℝ) + 1) / 2 ≤ (T' : ℝ) := this
    linarith
  have hyprop : ((T' : Itime) : ℝ) ∈ Iio (1 : ℝ) ∨ (y.1 : Y) = base T' :=
    y.2
  have hy : (y.1 : Y) = plus 2 :=
    hyprop.resolve_left (fun h => by
      have h' : (T' : ℝ) < 1 := h
      linarith)
  -- The gap between the two kernels at the times of `[0, 1/4]`.
  set c : ℝ := 2 * (2 * weight 100 2 1 - 1) with hc_def
  have hc : 0 < c := by
    have := half_lt_weight 100 2 1
    rw [hc_def]
    linarith
  have hsub : Icc (0 : ℝ) (1 / 4) ⊆ P.times ∩ Iio ((tt none : P.times) : ℝ) :=
    fun s hs => ⟨show s ∈ Icc (0 : ℝ) 1 from ⟨hs.1, by linarith [hs.2]⟩,
      show s < 1 by linarith [hs.2]⟩
  obtain ⟨-, -, E, -, -, hvol, hW⟩ := hconv 0 (1 / 4) hsub
  have hev1 := hW (ENNReal.ofReal (c / 2)) (ENNReal.ofReal_pos.mpr (by linarith))
  have hev2 : ∀ᶠ n in atTop, volume (E n) < ENNReal.ofReal (1 / 4) :=
    hvol.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by norm_num)))
  obtain ⟨n, h1, h2⟩ := (hev1.and hev2).exists
  obtain ⟨t, htI, htE⟩ : ∃ t ∈ Icc (0 : ℝ) (1 / 4), t ∉ E n := by
    by_contra hcon
    have hsubE : Icc (0 : ℝ) (1 / 4) ⊆ E n := fun s hs => by_contra fun hsE => hcon ⟨s, hs, hsE⟩
    have hle' := measure_mono (μ := volume) hsubE
    rw [Real.volume_Icc, sub_zero] at hle'
    exact absurd h2 (not_lt.mpr hle')
  have htP : t ∈ P.times := show t ∈ Icc (0 : ℝ) 1 from ⟨htI.1, by linarith [htI.2]⟩
  have hn : t ∈ P.times ∩ Iio ((tt ((some n).map κ) : P.times) : ℝ) :=
    ⟨htP, show t < (tn (κ n) : ℝ) by linarith [htI.2, half_le_tn (κ n)]⟩
  have h₀ : t ∈ P.times ∩ Iio ((tt (none.map κ) : P.times) : ℝ) :=
    ⟨htP, show t < 1 by linarith [htI.2]⟩
  have hcommon : t ∈ ((((constant P.flow Unit).reindex fun _ : Option ℕ => ()).reindex
      (Option.map κ)).restrictTime (inter_subset_left :
        P.times ∩ Icc 0 (1 / 4) ⊆ P.times)).commonTimes (some n) none :=
    show t ∈ (P.times ∩ (P.times ∩ Icc 0 (1 / 4))) ∩ (P.times ∩ (P.times ∩ Icc 0 (1 / 4))) from
      ⟨⟨htP, htP, htI⟩, ⟨htP, htP, htI⟩⟩
  have hbound := h1 t hn h₀ hcommon htE
  -- The ambient test function.
  set C' := (((constant P.flow Unit).reindex fun _ : Option ℕ => ()).reindex
      (Option.map κ)).restrictTime (inter_subset_left : P.times ∩ Icc 0 (1 / 4) ⊆ P.times)
  let kf := kernelFlowFrom P.flow (tt (some (κ n))) (xn (κ n))
    (S := P.times ∩ Iio ((tt (some (κ n)) : P.times) : ℝ)) inter_subset_left
    fun _ hs => hs.2.le
  have hlow := abs_integral_comp_sub_le_mul_wassersteinOnePrimal
    (kf.probability ⟨t, hn⟩) (μ.probability ⟨t, h₀⟩)
    (C'.measurable_embedding (some n) ⟨t, hcommon.1⟩)
    (C'.measurable_embedding none ⟨t, hcommon.2⟩)
    (distPlus ⟨t, htP⟩) (lipschitzWith_distPlus ⟨t, htP⟩)
  have hK : ((1 : ℝ≥0) : ℝ≥0∞) *
      wassersteinOnePrimal ((kf.probability ⟨t, hn⟩).map (C'.embedding (some n) ⟨t, hcommon.1⟩))
        ((μ.probability ⟨t, h₀⟩).map (C'.embedding none ⟨t, hcommon.2⟩)) ≤
      ENNReal.ofReal (c / 2) := by
    rw [ENNReal.coe_one, one_mul]
    exact hbound
  have hlow' := hlow.trans hK
  -- Evaluate both integrals.
  have hT'lt : (⟨t, htP⟩ : Itime) ≤ T' := by
    change t ≤ (T' : ℝ)
    rw [hT'1]
    linarith [htI.2]
  have e1 : ∫ z, distPlus ⟨t, htP⟩ (C'.embedding (some n) ⟨t, hcommon.1⟩ z)
      ∂(kf.probability ⟨t, hn⟩).toMeasure = 2 * weight 100 2 ((tn (κ n) : ℝ) - t) := by
    have hlt : (⟨t, htP⟩ : Itime) ≤ tn (κ n) := le_of_lt hn.2
    refine (integral_dist_plus ⟨t, htP⟩ (tn (κ n)) hlt (xn (κ n))).trans ?_
    change weight 100 2 ((tn (κ n) : ℝ) - t) * dist (minus 2 : Y) (plus 2) +
        (1 - weight 100 2 ((tn (κ n) : ℝ) - t)) * dist (swap (minus 2 : Y)) (plus 2) =
      2 * weight 100 2 ((tn (κ n) : ℝ) - t)
    rw [swap_minus, dist_self, dist_comm (minus 2 : Y), dist_plus_minus two_pos]
    ring
  have e2 : ∫ z, distPlus ⟨t, htP⟩ (C'.embedding none ⟨t, hcommon.2⟩ z)
      ∂(μ.probability ⟨t, h₀⟩).toMeasure = 2 * (1 - weight 100 2 (1 - t)) := by
    subst hμ
    refine (integral_dist_plus ⟨t, htP⟩ T' hT'lt y).trans ?_
    change weight 100 2 ((T' : ℝ) - t) * dist (y.1 : Y) (plus 2) +
        (1 - weight 100 2 ((T' : ℝ) - t)) * dist (swap (y.1 : Y)) (plus 2) =
      2 * (1 - weight 100 2 (1 - t))
    rw [hy, hT'1, swap_plus, dist_self, dist_comm (minus 2 : Y), dist_plus_minus two_pos]
    ring
  have hw1 := weight_antitone (D := 2) (by norm_num : (0 : ℝ) ≤ 100)
    (show (tn (κ n) : ℝ) - t ≤ 1 by linarith [htI.1, tn_lt_one (κ n)])
  have hw2 := weight_antitone (D := 2) (by norm_num : (0 : ℝ) ≤ 100)
    (show 1 - t ≤ 1 by linarith [htI.1])
  have key : ENNReal.ofReal |2 * weight 100 2 ((tn (κ n) : ℝ) - t) -
      2 * (1 - weight 100 2 (1 - t))| ≤ ENNReal.ofReal (c / 2) := by
    convert hlow' using 4
    · exact e1.symm
    · exact e2.symm
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp key
  have hge : c ≤ 2 * weight 100 2 ((tn (κ n) : ℝ) - t) - 2 * (1 - weight 100 2 (1 - t)) := by
    rw [hc_def]
    linarith
  have := le_abs_self (2 * weight 100 2 ((tn (κ n) : ℝ) - t) - 2 * (1 - weight 100 2 (1 - t)))
  linarith

/-! ### The journal's remark, assembled -/

/-- The constant sequence of `P` in its trivial correspondence. -/
abbrev Cconst := (constant P.flow Unit).reindex fun _ : Option ℕ => ()

/-- **Journal Remark 6.21 (abstract analogue): the limit of Theorem 6.20 need not be a conjugate
heat kernel.** For the branch `B` of the two-point flow that discards `minus` at the final
time `1`:
* every hypothesis of journal Theorem 6.20 holds for the constant sequence of the pair `P` in
  its trivial correspondence, the points `xₙ = minus` at the times `1 - 1/(n+2) → 1`, the actual
  limit time `1` of `P`, `H = 100` and `D = 2`;
* hence (Theorem 6.20) along a subsequence `κ` there is a limit conjugate heat flow `μ` on
  `[0, 1)` with the variance bound (6.29) and the convergence (6.30);
* this limit is not the conjugate heat kernel of any point of `B` at any time. -/
theorem exists_kernelFlowFrom_limit_ne_kernelFlowFrom :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ μ : (P.flow.restrict (inter_subset_left :
        P.times ∩ Iio ((tt none : P.times) : ℝ) ⊆ P.times)).ConjugateHeatFlow,
      (∀ s, metricVariance (μ.probability s).toMeasure (μ.probability s).toMeasure ≤
        ENNReal.ofReal (((100 : ℝ≥0) : ℝ) * (((tt none : P.times) : ℝ) - s))) ∧
      ConjugateFlowConvergesWithinOnCompacts (Cconst.reindex (Option.map κ))
        (fun o => P.times ∩ Iio ((tt (o.map κ) : P.times) : ℝ)) (fun _ => inter_subset_left)
        (fun o => match o with
          | none => μ
          | some k => kernelFlowFrom P.flow (tt (some (κ k))) (xn (κ k))
              inter_subset_left fun _ hs => hs.2.le)
        P.times ∧
      ∀ (T' : P.times) (y : P.flow.Slice T')
        (hle : ∀ s ∈ P.times ∩ Iio ((tt none : P.times) : ℝ), s ≤ T'),
        μ ≠ kernelFlowFrom P.flow T' y inter_subset_left hle := by
  obtain ⟨κ, hκ, μ, hvar, hconv⟩ :=
    ConvergesWithinOnCompacts.exists_kernelFlowFrom_limit_of_mem_times
      (P := fun _ : Option ℕ => P) ordConnected_Icc (convergesWithinOnCompacts_const P)
      (H := 100) (fun _ => B_isHConcentrated) tt tendsto_tn
      ⟨0, ⟨le_rfl, zero_le_one⟩, show (0 : ℝ) < 1 by norm_num⟩ xn xn_transport_le
  exact ⟨κ, hκ, μ, hvar, hconv, fun T' y hle => limit_ne_kernelFlowFrom κ μ hconv T' y hle⟩

end Bamler.MetricFlow.KernelLimitAnalogue
