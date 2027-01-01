/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatIntegrability
import RicciFlow.Bamler.MetricFlow.HeatIntegrabilityGaussianRatio
import RicciFlow.Bamler.MetricFlow.ConjugateEvolution

/-!
# Signed heat flows need not be backward integrable

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Proposition 3.15(d) (p. 1146) asserts that integrability of `u_t` against `μ_t` at one time
gives integrability at all times. This file refutes the backward direction for signed heat
flows on an actual metric flow (`not_forall_integrable_backward`).

The flow `signedFlow` lives on the two times `{0, 1}`. Every slice is the same closed countable
subset `carrier ⊆ ℝ`: a cluster `{0} ∪ {1/(j+3)}` of diameter `1/3` and far points
`16 (n+1)^2`. The backward rows from time `1` are
* the base measure `ρ`, with mass `(3/8) 4^{-k}` at each of the two near points of pair `k`,
  for every point of the cluster;
* `ν_n = ρ/2 + σ_n/2` at the far point of index `n`, where `σ_n` is uniform on pair `n`.

The rows are mutually comparable with ratio at most `2 · 4^{level}`, and the far points are
spread out. With the quantile estimate of `HeatIntegrabilityGaussianRatio.lean` this proves
the restricted Gaussian law of journal Lemma 3.3, so `signedFlow` is a metric flow.

The heat flow `signedHeat` takes the values `± 2^k` on pair `k` at time `0`. It is integrable
against every row, and its integral against each `σ_n` cancels, so its time-one slice is
bounded. For the conjugate heat flow with terminal law `∑ 2^{-(n+1)} δ_{far n}`, the time-one
slice is integrable, but the time-zero slice is not: `∫ |u_0| dν_n ≥ 2^{n-1}`.

The correct general statement is the Tonelli criterion
`HeatFlow.integrable_iff_integrable_abs_heat`; here the evolution of `|u_0|` is not
integrable at time one (`not_integrable_absHeat_one`).
-/

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace Bamler.MetricFlow.SignedBackward

/-! ### The slice -/

/-- The cluster points `1 / (j + 3)`. -/
noncomputable def seqPt (j : ℕ) : ℝ := 1 / ((j : ℝ) + 3)

/-- The far points `16 (n + 1)^2`. -/
noncomputable def farPt (n : ℕ) : ℝ := 16 * ((n : ℝ) + 1) ^ 2

/-- The common slice: a cluster at the origin and the far points. -/
def carrier : Set ℝ := insert 0 (range seqPt) ∪ range farPt

/-- The cluster points are positive. -/
theorem seqPt_pos (j : ℕ) : 0 < seqPt j := by
  unfold seqPt
  positivity

/-- The cluster points are at most `1/3`. -/
theorem seqPt_le (j : ℕ) : seqPt j ≤ 1 / 3 := by
  unfold seqPt
  apply one_div_le_one_div_of_le (by norm_num)
  linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]

/-- The cluster points are distinct. -/
theorem seqPt_injective : Function.Injective seqPt := by
  intro i j h
  unfold seqPt at h
  rw [one_div, one_div, inv_inj, add_left_inj, Nat.cast_inj] at h
  exact h

/-- The far points are at least `16`. -/
theorem sixteen_le_farPt (n : ℕ) : 16 ≤ farPt n := by
  unfold farPt
  nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

/-- The cluster points accumulate at the origin. -/
theorem tendsto_seqPt : Tendsto seqPt atTop (𝓝 0) := by
  unfold seqPt
  exact tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- The common slice is closed in `ℝ`. -/
theorem isClosed_carrier : IsClosed carrier := by
  apply IsClosed.union tendsto_seqPt.isCompact_insert_range.isClosed
  apply Metric.isClosed_of_pairwise_le_dist one_pos
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  have hij : i ≠ j := fun h => hne (by rw [h])
  rw [Real.dist_eq]
  unfold farPt
  rcases lt_or_gt_of_ne hij with h | h
  · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    rw [abs_sub_comm, abs_of_nonneg (by nlinarith [(i.cast_nonneg : (0 : ℝ) ≤ i)])]
    nlinarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
  · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    rw [abs_of_nonneg (by nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])]
    nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]

/-- The common slice is countable. -/
theorem countable_carrier : carrier.Countable :=
  ((countable_range seqPt).insert 0).union (countable_range farPt)

/-- The common slice is complete. -/
instance : CompleteSpace carrier := isClosed_carrier.completeSpace_coe

/-- The common slice is countable, as a type. -/
instance : Countable carrier := countable_carrier.to_subtype

/-- Cluster points of the slice lie in `[0, 1/3]`. -/
theorem mem_cluster_of_lt {x : carrier} (hx : (x : ℝ) < 16) :
    0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1 / 3 := by
  rcases x.property with (h | ⟨j, hj⟩) | ⟨n, hn⟩
  · rw [h]
    norm_num
  · rw [← hj]
    exact ⟨(seqPt_pos j).le, seqPt_le j⟩
  · rw [← hn] at hx
    exact absurd hx (not_lt.mpr (sixteen_le_farPt n))

/-- Points of the slice beyond `16` are far points. -/
theorem exists_farPt_of_le {x : carrier} (hx : 16 ≤ (x : ℝ)) : ∃ n, (x : ℝ) = farPt n := by
  rcases x.property with (h | ⟨j, hj⟩) | ⟨n, hn⟩
  · rw [h] at hx
    norm_num at hx
  · rw [← hj] at hx
    linarith [seqPt_le j]
  · exact ⟨n, hn.symm⟩

/-- The origin as a point of the slice. -/
def origin : carrier := ⟨0, Or.inl (mem_insert 0 _)⟩

/-- The near point of pair `k` with sign `b`. -/
noncomputable def near (j : ℕ × Bool) : carrier :=
  ⟨seqPt (2 * j.1 + j.2.toNat), Or.inl (mem_insert_of_mem 0 ⟨_, rfl⟩)⟩

/-- The far point of index `n`. -/
noncomputable def far (n : ℕ) : carrier := ⟨farPt n, Or.inr ⟨n, rfl⟩⟩

/-- Distinct pairs and signs give distinct near points. -/
theorem near_injective : Function.Injective near := by
  rintro ⟨k, b⟩ ⟨k', b'⟩ h
  have h1 := seqPt_injective (congrArg Subtype.val h)
  simp only at h1
  cases b <;> cases b' <;> simp at h1 <;> simp <;> omega

/-- The near points lie within `1/3` of the origin. -/
theorem dist_near_origin (j : ℕ × Bool) : dist (near j) origin ≤ 1 / 3 := by
  rw [Subtype.dist_eq, Real.dist_eq]
  change |seqPt _ - 0| ≤ 1 / 3
  rw [sub_zero, abs_of_pos (seqPt_pos _)]
  exact seqPt_le _

/-! ### Levels -/

/-- The level of a point: `0` on the cluster and `n + 1` at the far point of index `n`. -/
noncomputable def level (x : carrier) : ℕ :=
  if (x : ℝ) < 16 then 0 else ⌊Real.sqrt ((x : ℝ) / 16)⌋₊

/-- A far point of index `n` has level `n + 1`. -/
theorem level_farPt {x : carrier} {n : ℕ} (hx : (x : ℝ) = farPt n) : level x = n + 1 := by
  unfold level
  rw [ite_eq_right (by rw [hx]; exact not_lt.mpr (sixteen_le_farPt n)), hx]
  unfold farPt
  rw [show 16 * ((n : ℝ) + 1) ^ 2 / 16 = ((n : ℝ) + 1) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  exact_mod_cast Nat.floor_natCast (n + 1)

/-- The far point of index `n` has level `n + 1`. -/
theorem level_far (n : ℕ) : level (far n) = n + 1 := level_farPt rfl

/-- Near points have level zero. -/
theorem level_near (j : ℕ × Bool) : level (near j) = 0 := by
  unfold level
  rw [ite_eq_left]
  change seqPt _ < 16
  linarith [seqPt_le (2 * j.1 + j.2.toNat)]

/-- The origin has level zero. -/
theorem level_origin : level origin = 0 := by
  unfold level
  rw [ite_eq_left]
  change (0 : ℝ) < 16
  norm_num

/-- Points of level zero lie in `[0, 1/3]`. -/
theorem mem_cluster_of_level_eq_zero {x : carrier} (hx : level x = 0) :
    0 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1 / 3 := by
  by_cases h : (x : ℝ) < 16
  · exact mem_cluster_of_lt h
  · obtain ⟨n, hn⟩ := exists_farPt_of_le (not_lt.mp h)
    rw [level_farPt hn] at hx
    exact absurd hx (Nat.succ_ne_zero n)

/-- Points of level `n + 1` are the far point of index `n`. -/
theorem eq_farPt_of_level_eq_succ {x : carrier} {n : ℕ} (hx : level x = n + 1) :
    (x : ℝ) = farPt n := by
  by_cases h : (x : ℝ) < 16
  · unfold level at hx
    rw [ite_eq_left h] at hx
    exact absurd hx.symm (Nat.succ_ne_zero n)
  · obtain ⟨m, hm⟩ := exists_farPt_of_le (not_lt.mp h)
    rw [level_farPt hm, Nat.succ_inj] at hx
    rw [hm, hx]

/-- A point of level at most `n` lies below `16 n^2 + 1/3`. -/
theorem le_of_level_le {x : carrier} {n : ℕ} (hx : level x ≤ n) :
    (x : ℝ) ≤ 16 * (n : ℝ) ^ 2 + 1 / 3 := by
  rcases hl : level x with _ | m
  · linarith [(mem_cluster_of_level_eq_zero hl).2, sq_nonneg (n : ℝ)]
  · rw [eq_farPt_of_level_eq_succ hl]
    unfold farPt
    have hle : (m : ℝ) + 1 ≤ n := by
      have : m + 1 ≤ n := hl ▸ hx
      exact_mod_cast this
    have h0 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    nlinarith

/-- Points of distinct levels are at distance at least `16 L - 1/3`, where `L` is the larger
level. -/
theorem dist_ge_of_level_ne {x y : carrier} (h : level x ≠ level y) :
    16 * ((max (level x) (level y) : ℕ) : ℝ) - 1 / 3 ≤ dist x y := by
  wlog hlt : level x < level y generalizing x y
  · rw [dist_comm, max_comm]
    exact this (Ne.symm h) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h))
  obtain ⟨n, hn⟩ : ∃ n, level y = n + 1 := ⟨level y - 1, by omega⟩
  have hy := eq_farPt_of_level_eq_succ hn
  have hx := le_of_level_le (show level x ≤ n by omega)
  rw [max_eq_right hlt.le, hn, Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
  unfold farPt at hy
  rw [hy]
  push_cast
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [abs_of_nonneg (by nlinarith)]
  nlinarith

/-! ### Rows -/

/-- The mass of each of the two near points of pair `k`. -/
noncomputable def weight (k : ℕ) : ℝ := 3 / 8 * (1 / 4) ^ k

/-- The near-point weights are positive. -/
theorem weight_pos (k : ℕ) : 0 < weight k := by
  unfold weight
  positivity

/-- The base row `ρ`. -/
noncomputable def baseRow : Measure carrier :=
  Measure.sum fun j : ℕ × Bool => ENNReal.ofReal (weight j.1) • Measure.dirac (near j)

/-- The uniform measure on pair `n`. -/
noncomputable def pairRow (n : ℕ) : Measure carrier :=
  ENNReal.ofReal (1 / 2) • Measure.dirac (near (n, true)) +
    ENNReal.ofReal (1 / 2) • Measure.dirac (near (n, false))

/-- The row at the far point of index `n`. -/
noncomputable def farRow (n : ℕ) : Measure carrier :=
  ENNReal.ofReal (1 / 2) • baseRow + ENNReal.ofReal (1 / 2) • pairRow n

/-- The row at a point of a given level. -/
noncomputable def levelRow : ℕ → Measure carrier
  | 0 => baseRow
  | n + 1 => farRow n

/-- The backward row at a point. -/
noncomputable def row (x : carrier) : Measure carrier := levelRow (level x)

/-- The pair masses are summable. -/
theorem summable_two_mul_weight : Summable fun k => 2 * weight k := by
  unfold weight
  exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (3 / 8)).mul_left 2

/-- The pair masses sum to one. -/
theorem tsum_two_mul_weight : ∑' k, 2 * weight k = 1 := by
  unfold weight
  rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- The base row is a probability measure. -/
instance : IsProbabilityMeasure baseRow := by
  constructor
  rw [baseRow, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.tsum_prod (f := fun k (_ : Bool) => ENNReal.ofReal (weight k))]
  simp only [tsum_fintype, Fintype.sum_bool]
  rw [show (fun k => ENNReal.ofReal (weight k) + ENNReal.ofReal (weight k)) =
      fun k => ENNReal.ofReal (2 * weight k) by
    funext k
    rw [two_mul, ENNReal.ofReal_add (weight_pos k).le (weight_pos k).le]]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by linarith [weight_pos k])
    summable_two_mul_weight, tsum_two_mul_weight, ENNReal.ofReal_one]

/-- Two halves make one, in `ℝ≥0∞`. -/
theorem half_add_half : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Each pair row is a probability measure. -/
instance (n : ℕ) : IsProbabilityMeasure (pairRow n) := by
  constructor
  simp only [pairRow, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
    mul_one, half_add_half]

/-- Each far row is a probability measure. -/
instance (n : ℕ) : IsProbabilityMeasure (farRow n) := by
  constructor
  simp only [farRow, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
    mul_one, half_add_half]

/-- Each level row is a probability measure. -/
instance (n : ℕ) : IsProbabilityMeasure (levelRow n) := by
  cases n <;> simp only [levelRow] <;> infer_instance

/-- Each backward row is a probability measure. -/
instance (x : carrier) : IsProbabilityMeasure (row x) := by
  unfold row
  infer_instance

/-- The two near points of a pair carry at least their weight under the base row. -/
theorem baseRow_ge_pair (n : ℕ) {B : Set carrier} (hB : MeasurableSet B) :
    ENNReal.ofReal (weight n) * (Measure.dirac (near (n, true)) B +
      Measure.dirac (near (n, false)) B) ≤ baseRow B := by
  rw [baseRow, Measure.sum_apply _ hB, mul_add]
  have hne : ((n, true) : ℕ × Bool) ≠ (n, false) := by simp
  have h := ENNReal.sum_le_tsum (f := fun j : ℕ × Bool =>
    (ENNReal.ofReal (weight j.1) • Measure.dirac (near j)) B) {(n, true), (n, false)}
  rw [Finset.sum_pair hne] at h
  simpa only [Measure.smul_apply, smul_eq_mul] using h

/-- The base row is dominated by twice every row. -/
theorem baseRow_le_row (x : carrier) : baseRow ≤ ENNReal.ofReal 2 • row x := by
  unfold row
  rcases Nat.eq_zero_or_eq_succ_pred (level x) with h | h
  · rw [h, levelRow]
    refine Measure.le_iff.mpr fun B hB => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left zero_le (by norm_num)
  · rw [h, levelRow, farRow]
    refine Measure.le_iff.mpr fun B hB => ?_
    simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul, mul_add, ← mul_assoc]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num

/-- Every row is dominated by `4 ^ level` times the base row. -/
theorem row_le_baseRow (x : carrier) :
    row x ≤ ENNReal.ofReal ((4 : ℝ) ^ level x) • baseRow := by
  unfold row
  rcases Nat.eq_zero_or_eq_succ_pred (level x) with h | h
  · rw [h, levelRow, pow_zero, ENNReal.ofReal_one, one_smul]
  · rw [h, levelRow, farRow]
    set n := level x - 1
    refine Measure.le_iff.mpr fun B hB => ?_
    simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul, pairRow]
    have hpair := baseRow_ge_pair n hB
    have hw := weight_pos n
    have hq : (1 / 2 : ℝ) * (1 / 2) = 1 / (4 * weight n) * weight n := by
      field_simp
      norm_num
    have hc : ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (1 / 2) * Measure.dirac (near (n, true)) B +
        ENNReal.ofReal (1 / 2) * Measure.dirac (near (n, false)) B) ≤
        ENNReal.ofReal (1 / (4 * weight n)) * baseRow B := by
      calc _ = ENNReal.ofReal (1 / (4 * weight n)) * (ENNReal.ofReal (weight n) *
            (Measure.dirac (near (n, true)) B + Measure.dirac (near (n, false)) B)) := by
            rw [← mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_mul (by positivity), hq]
        _ ≤ _ := by gcongr
    have hreal : 1 / 2 + 1 / (4 * weight n) ≤ (4 : ℝ) ^ (n + 1) := by
      have h4 : 1 / (4 * weight n) = 2 / 3 * 4 ^ n := by
        unfold weight
        rw [one_div_pow]
        field_simp
        norm_num
      rw [h4, pow_succ]
      nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num) (n := n)]
    calc ENNReal.ofReal (1 / 2) * baseRow B + ENNReal.ofReal (1 / 2) *
          (ENNReal.ofReal (1 / 2) * Measure.dirac (near (n, true)) B +
            ENNReal.ofReal (1 / 2) * Measure.dirac (near (n, false)) B)
        ≤ ENNReal.ofReal (1 / 2) * baseRow B + ENNReal.ofReal (1 / (4 * weight n)) *
            baseRow B := add_le_add le_rfl hc
      _ = ENNReal.ofReal (1 / 2 + 1 / (4 * weight n)) * baseRow B := by
          rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by positivity)]
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ (n + 1)) * baseRow B := by
          gcongr

/-- Any two rows are comparable with ratio `2 · 4 ^ L`, where `L` is the larger level. -/
theorem row_le_row (x y : carrier) :
    row x ≤ ENNReal.ofReal (2 * (4 : ℝ) ^ max (level x) (level y)) • row y := by
  calc row x ≤ ENNReal.ofReal ((4 : ℝ) ^ level x) • baseRow := row_le_baseRow x
    _ ≤ ENNReal.ofReal ((4 : ℝ) ^ level x) • (ENNReal.ofReal 2 • row y) := by
        refine Measure.le_iff.mpr fun B hB => ?_
        simp only [Measure.smul_apply, smul_eq_mul]
        gcongr
        exact Measure.le_iff'.mp (baseRow_le_row y) B
    _ ≤ _ := by
        rw [smul_smul, ← ENNReal.ofReal_mul (by positivity)]
        refine Measure.le_iff.mpr fun B hB => ?_
        simp only [Measure.smul_apply, smul_eq_mul]
        gcongr ENNReal.ofReal ?_ * _
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
          (by norm_num)

/-- A set avoiding every near point is null for every row. -/
theorem row_apply_eq_zero (x : carrier) {B : Set carrier} (h : ∀ j, near j ∉ B) :
    row x B = 0 := by
  have hB : MeasurableSet B := (Set.to_countable B).measurableSet
  have hbase : baseRow B = 0 := by
    rw [baseRow, Measure.sum_apply _ hB]
    simp [Measure.dirac_apply' _ hB, h]
  unfold row
  rcases Nat.eq_zero_or_eq_succ_pred (level x) with hl | hl
  · rw [hl, levelRow]
    exact hbase
  · rw [hl, levelRow, farRow, pairRow]
    simp [Measure.dirac_apply' _ hB, h, hbase]

/-- Every row is concentrated on the near points, within `1/3` of the origin. -/
theorem ae_row_near (x : carrier) : ∀ᵐ y ∂row x, dist y origin ≤ 1 / 3 := by
  rw [ae_iff]
  apply row_apply_eq_zero
  intro j hj
  exact hj (dist_near_origin j)

/-! ### The kernel and the Gaussian law -/

/-- The backward kernel from time one to time zero. -/
noncomputable def rowKernel : Kernel carrier carrier where
  toFun := row
  measurable' := measurable_of_countable _

/-- The rows of the row kernel. -/
theorem rowKernel_apply (x : carrier) : rowKernel x = row x := rfl

/-- The row kernel is Markov. -/
instance : IsMarkovKernel rowKernel :=
  ⟨fun x => by rw [rowKernel_apply]; infer_instance⟩

/-- The profile preimage of the row integral of `Φ ∘ f`. -/
noncomputable def rowQuantile (f : carrier → ℝ) (hf : Measurable f) (x : carrier) : ℝ :=
  gaussianQuantile ⟨∫ y, gaussianProfile (f y) ∂row x,
    integral_gaussianProfile_mem_Ioo (row x) hf⟩

/-- The defining property of `rowQuantile`. -/
theorem gaussianProfile_rowQuantile (f : carrier → ℝ) (hf : Measurable f) (x : carrier) :
    gaussianProfile (rowQuantile f hf x) = ∫ y, gaussianProfile (f y) ∂row x :=
  gaussianProfile_gaussianQuantile _

/-- Points of the same level have the same row quantile. -/
theorem rowQuantile_eq_of_level_eq (f : carrier → ℝ) (hf : Measurable f) {x y : carrier}
    (h : level x = level y) : rowQuantile f hf x = rowQuantile f hf y := by
  have hr : row x = row y := by rw [row, row, h]
  unfold rowQuantile
  congr 2
  rw [hr]

/-- The restricted Gaussian law for the row kernel at time separation one. -/
theorem lipschitzWith_rowQuantile {T : ℝ≥0} (hT : 0 < T) {f : carrier → ℝ}
    (hf : LipschitzWith (NNReal.sqrt T)⁻¹ f) :
    LipschitzWith (NNReal.sqrt (1 + T))⁻¹ (rowQuantile f hf.continuous.measurable) := by
  have hfm : Measurable f := hf.continuous.measurable
  set g := rowQuantile f hfm with hg
  set τ : ℝ := (T : ℝ) with hτdef
  have hτ : 0 < τ := hT
  set sτ := Real.sqrt τ with hsτdef
  have hsτ : 0 < sτ := Real.sqrt_pos.mpr hτ
  have hu01 : ∀ z, gaussianProfile (f z) ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨(gaussianProfile_mem_Ioo _).1.le, (gaussianProfile_mem_Ioo _).2.le⟩
  have hrange : ∀ x, g x ∈ Icc (f origin - sτ⁻¹ * (1 / 3)) (f origin + sτ⁻¹ * (1 / 3)) := by
    intro x
    apply mem_Icc_of_gaussianProfile_eq_integral hfm _ (gaussianProfile_rowQuantile f hfm x)
    filter_upwards [ae_row_near x] with y hy
    have hd := hf.dist_le_mul y origin
    rw [Real.dist_eq] at hd
    have hK : (((NNReal.sqrt T)⁻¹ : ℝ≥0) : ℝ) = sτ⁻¹ := by
      rw [NNReal.coe_inv, Real.coe_sqrt]
    rw [hK] at hd
    have hb : sτ⁻¹ * dist y origin ≤ sτ⁻¹ * (1 / 3) :=
      mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hsτ.le)
    have habs := abs_le.mp (hd.trans hb)
    constructor <;> linarith [habs.1, habs.2]
  have hcomp : ∀ x y, |g x - g y| ≤ 6 + 4 * ((max (level x) (level y) : ℕ) : ℝ) := by
    intro x y
    set L := max (level x) (level y)
    have hA : (1 : ℝ) ≤ 2 * 4 ^ L := by
      have := one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num) (n := L)
      linarith
    have hyx := row_le_row y x
    rw [max_comm] at hyx
    have h := abs_sub_le_of_gaussianProfile_eq_integral hA (row_le_row x y) hyx
      (continuous_gaussianProfile.measurable.comp hfm) hu01
      (gaussianProfile_rowQuantile f hfm x) (gaussianProfile_rowQuantile f hfm y)
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
      linarith
    have hlog : Real.log (2 * 4 ^ L) ≤ 1 + 2 * (L : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      nlinarith [(L.cast_nonneg : (0 : ℝ) ≤ L)]
    linarith
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hK : (((NNReal.sqrt (1 + T))⁻¹ : ℝ≥0) : ℝ) = (Real.sqrt (1 + τ))⁻¹ := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_add, NNReal.coe_one]
  rw [hK, Real.dist_eq]
  by_cases hl : level x = level y
  · rw [hg, rowQuantile_eq_of_level_eq f hfm hl, sub_self, abs_zero]
    positivity
  set L : ℕ := max (level x) (level y) with hL
  have hL1 : (1 : ℝ) ≤ L := by
    have : 1 ≤ L := by omega
    exact_mod_cast this
  have hD := dist_ge_of_level_ne hl
  rw [← hL] at hD
  set s1 := Real.sqrt (1 + τ) with hs1def
  have hs1 : 0 < s1 := Real.sqrt_pos.mpr (by linarith)
  rw [inv_mul_eq_div, le_div_iff₀ hs1]
  have habs0 := abs_nonneg (g x - g y)
  rcases le_total τ 1 with hτ1 | hτ1
  · have hs1le : s1 ≤ 3 / 2 := by
      rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hc := hcomp x y
    rw [← hL] at hc
    nlinarith
  · have hs1le : s1 ≤ 3 / 2 * sτ := by
      have h94 : Real.sqrt (9 / 4 * τ) = 3 / 2 * sτ := by
        rw [Real.sqrt_mul (by norm_num), show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [← h94]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hgx := hrange x
    have hgy := hrange y
    have hdiff : |g x - g y| ≤ 2 * (sτ⁻¹ * (1 / 3)) := by
      rw [abs_le]
      constructor <;> linarith [hgx.1, hgx.2, hgy.1, hgy.2]
    have hmul : |g x - g y| * sτ ≤ 2 / 3 := by
      calc |g x - g y| * sτ ≤ 2 * (sτ⁻¹ * (1 / 3)) * sτ :=
            mul_le_mul_of_nonneg_right hdiff hsτ.le
        _ = 2 / 3 := by field_simp
    nlinarith

/-! ### The metric flow on two times -/

/-- The two times `0` and `1`. -/
def times : Set ℝ := {0, 1}

/-- The time `0`. -/
def time0 : times := ⟨0, by simp [times]⟩

/-- The time `1`. -/
def time1 : times := ⟨1, by simp [times]⟩

/-- Time zero precedes time one. -/
theorem time0_lt_time1 : time0 < time1 :=
  Subtype.coe_lt_coe.mp (show (0 : ℝ) < 1 by norm_num)

/-- Time one is the greatest time. -/
theorem le_time1 (t : times) : t ≤ time1 := by
  rcases t.property with h | h <;>
    exact Subtype.coe_le_coe.mp (by change (t : ℝ) ≤ 1; rw [h]; try norm_num)

/-- The only strictly ordered pair of times is `0 < 1`. -/
theorem lt_iff_eq (s t : times) (h : s < t) : s = time0 ∧ t = time1 := by
  have hs : (s : ℝ) = 0 ∨ (s : ℝ) = 1 := s.property
  have ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1 := t.property
  have hlt : (s : ℝ) < t := h
  constructor
  · apply Subtype.ext
    rcases hs with hs | hs
    · exact hs
    · rcases ht with ht | ht <;> linarith
  · apply Subtype.ext
    rcases ht with ht | ht
    · rcases hs with hs | hs <;> linarith
    · exact ht

/-- The kernels of the two-time flow: identity at equal times and the row kernel from time one
to time zero. -/
noncomputable def flowKernel (s t : times) (_ : s ≤ t) : Kernel carrier carrier :=
  if s = t then Kernel.id else rowKernel

/-- The kernels of the two-time flow are Markov. -/
instance (s t : times) (hst : s ≤ t) : IsMarkovKernel (flowKernel s t hst) := by
  unfold flowKernel
  split <;> infer_instance

/-- Equal-time kernels are the identity. -/
theorem flowKernel_refl (t : times) : flowKernel t t le_rfl = Kernel.id := by
  simp [flowKernel]

/-- The two-time kernels reproduce. -/
theorem flowKernel_comp (r s t : times) (hrs : r ≤ s) (hst : s ≤ t) :
    flowKernel r s hrs ∘ₖ flowKernel s t hst = flowKernel r t (hrs.trans hst) := by
  by_cases hrs' : r = s
  · subst s
    simp [flowKernel]
  · by_cases hst' : s = t
    · subst t
      simp [flowKernel]
    · have h1 := lt_iff_eq r s (lt_of_le_of_ne hrs hrs')
      have h2 := lt_iff_eq s t (lt_of_le_of_ne hst hst')
      exact absurd (h1.2.symm.trans h2.1) (ne_of_gt time0_lt_time1)

/-- The two-time kernels satisfy the restricted Gaussian law of journal Lemma 3.3. -/
theorem restrictedGaussianLaw_flowKernel :
    RestrictedGaussianLaw (Slice := fun _ : times => carrier) flowKernel := by
  intro s t hst T hT f hf
  obtain ⟨rfl, rfl⟩ := lt_iff_eq s t hst
  refine ⟨rowQuantile f hf.continuous.measurable, ?_, fun x => ?_⟩
  · have h1 : Real.toNNReal ((time1 : ℝ) - (time0 : ℝ)) = 1 := by
      change Real.toNNReal (1 - 0) = 1
      simp
    rw [h1]
    exact lipschitzWith_rowQuantile hT hf
  · rw [flowKernel, ite_eq_right (ne_of_lt time0_lt_time1), rowKernel_apply,
      gaussianProfile_rowQuantile]

/-- An actual metric flow on the two times `{0, 1}` whose backward rows are comparable but not
uniformly comparable. -/
noncomputable abbrev signedFlow : MetricFlow.{0} times where
  Slice _ := carrier
  metric _ := inferInstance
  complete _ := inferInstance
  separable _ := inferInstance
  measurableSpace _ := inferInstance
  borelSpace _ := inferInstance
  kernel := flowKernel
  markov _ _ _ := inferInstance
  kernel_refl := flowKernel_refl
  kernel_comp := flowKernel_comp
  gaussian_regularization := restrictedGaussianLaw_flowKernel.full

/-- The backward rows of `signedFlow` from time one. -/
theorem signedFlow_kernel_of_lt (hst : time0 ≤ time1) (x : carrier) :
    signedFlow.kernel time0 time1 hst x = row x := by
  change flowKernel time0 time1 hst x = row x
  rw [flowKernel, ite_eq_right (ne_of_lt time0_lt_time1), rowKernel_apply]

/-! ### Heat flows from time-zero data -/

/-- The heat flow on `signedFlow` with time-zero data `w`, integrable against every row. -/
noncomputable def heatOfData (w : carrier → ℝ) (hw : ∀ x, Integrable w (row x)) :
    signedFlow.HeatFlow where
  value t := if (t : ℝ) = 0 then w else fun x => ∫ y, w y ∂row x
  integrable s t hst x := by
    by_cases hst' : s = t
    · subst hst'
      change Integrable _ (flowKernel s s hst x)
      rw [flowKernel, ite_eq_left rfl, Kernel.id_apply]
      exact integrable_dirac enorm_lt_top
    · obtain ⟨rfl, rfl⟩ := lt_iff_eq s t (lt_of_le_of_ne hst hst')
      rw [signedFlow_kernel_of_lt, ite_eq_left (show ((time0 : times) : ℝ) = 0 from rfl)]
      exact hw x
  reproduction s t hst x := by
    by_cases hst' : s = t
    · subst hst'
      change _ = ∫ y, _ ∂flowKernel s s hst x
      rw [flowKernel, ite_eq_left rfl, Kernel.id_apply, integral_dirac]
    · obtain ⟨rfl, rfl⟩ := lt_iff_eq s t (lt_of_le_of_ne hst hst')
      rw [signedFlow_kernel_of_lt, ite_eq_left (show ((time0 : times) : ℝ) = 0 from rfl),
        ite_eq_right (show ((time1 : times) : ℝ) ≠ 0 by change (1 : ℝ) ≠ 0; norm_num)]

/-- The time-zero slice of `heatOfData`. -/
theorem heatOfData_zero (w : carrier → ℝ) (hw : ∀ x, Integrable w (row x)) :
    (heatOfData w hw).value time0 = w :=
  ite_eq_left (show ((time0 : times) : ℝ) = 0 from rfl)

/-- The time-one slice of `heatOfData` is the row evolution. -/
theorem heatOfData_one (w : carrier → ℝ) (hw : ∀ x, Integrable w (row x)) :
    (heatOfData w hw).value time1 = fun x => ∫ y, w y ∂row x :=
  ite_eq_right (show ((time1 : times) : ℝ) ≠ 0 by change (1 : ℝ) ≠ 0; norm_num)

/-! ### The signed data -/

/-- The signed values `+2^k` and `-2^k` at the two near points of pair `k`. -/
noncomputable def signedValues (j : ℕ × Bool) : ℝ := if j.2 then (2 : ℝ) ^ j.1 else -(2 : ℝ) ^ j.1

/-- Time-zero data: the signed values on the near points and zero elsewhere. -/
noncomputable def signedData : carrier → ℝ := Function.extend near signedValues 0

/-- The signed data at a near point. -/
theorem signedData_near (j : ℕ × Bool) : signedData (near j) = signedValues j :=
  near_injective.extend_apply _ _ _

/-- The size of the signed data at a near point of pair `k` is `2^k`. -/
theorem enorm_signedData_near (j : ℕ × Bool) :
    ‖signedData (near j)‖ₑ = ENNReal.ofReal ((2 : ℝ) ^ j.1) := by
  rw [signedData_near, Real.enorm_eq_ofReal_abs, signedValues]
  split <;> simp only [abs_neg, abs_pow, abs_two]

/-- The absolute value of the signed data has finite integral for the base row. -/
theorem lintegral_enorm_signedData_baseRow :
    ∫⁻ y, ‖signedData y‖ₑ ∂baseRow ≠ ∞ := by
  rw [baseRow, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, enorm_signedData_near, smul_eq_mul]
  rw [ENNReal.tsum_prod (f := fun k (_ : Bool) =>
    ENNReal.ofReal (weight k) * ENNReal.ofReal ((2 : ℝ) ^ k))]
  simp only [tsum_fintype, Fintype.sum_bool]
  have hsum : Summable fun k => 2 * (weight k * (2 : ℝ) ^ k) := by
    have : (fun k => 2 * (weight k * (2 : ℝ) ^ k)) = fun k => 3 / 4 * (1 / 2 : ℝ) ^ k := by
      funext k
      unfold weight
      have h2 : (1 / 2 : ℝ) ^ k = (1 / 4) ^ k * 2 ^ k := by
        rw [← mul_pow]
        norm_num
      rw [h2]
      ring
    rw [this]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have heq : (fun k => ENNReal.ofReal (weight k) * ENNReal.ofReal ((2 : ℝ) ^ k) +
      ENNReal.ofReal (weight k) * ENNReal.ofReal ((2 : ℝ) ^ k)) =
      fun k => ENNReal.ofReal (2 * (weight k * (2 : ℝ) ^ k)) := by
    funext k
    have hw := (weight_pos k).le
    rw [← ENNReal.ofReal_mul hw, two_mul,
      ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun k => by have := weight_pos k; positivity) hsum]
  exact ENNReal.ofReal_ne_top

/-- The signed data are integrable for the base row. -/
theorem integrable_signedData_baseRow : Integrable signedData baseRow :=
  ⟨(measurable_of_countable _).aestronglyMeasurable,
    lt_top_iff_ne_top.mpr lintegral_enorm_signedData_baseRow⟩

/-- Every function is integrable against a point mass of the slice. -/
theorem integrable_dirac_carrier (w : carrier → ℝ) (y : carrier) :
    Integrable w (Measure.dirac y) :=
  integrable_dirac enorm_lt_top

/-- Every function is integrable against a pair row. -/
theorem integrable_pairRow (w : carrier → ℝ) (n : ℕ) : Integrable w (pairRow n) :=
  ((integrable_dirac_carrier w _).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac_carrier w _).smul_measure ENNReal.ofReal_ne_top)

/-- The signed data are integrable against every backward row. -/
theorem integrable_signedData_row (x : carrier) : Integrable signedData (row x) := by
  unfold row
  rcases Nat.eq_zero_or_eq_succ_pred (level x) with h | h
  · rw [h, levelRow]
    exact integrable_signedData_baseRow
  · rw [h, levelRow, farRow]
    exact (integrable_signedData_baseRow.smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_pairRow _ _).smul_measure ENNReal.ofReal_ne_top)

/-- The signed data cancel on each pair. -/
theorem integral_signedData_pairRow (n : ℕ) : ∫ y, signedData y ∂pairRow n = 0 := by
  rw [pairRow, integral_add_measure ((integrable_dirac_carrier _ _).smul_measure
    ENNReal.ofReal_ne_top) ((integrable_dirac_carrier _ _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    signedData_near, signedData_near]
  simp [signedValues]

/-- The time-one evolution of the signed data is bounded. -/
theorem abs_integral_signedData_row_le (x : carrier) :
    |∫ y, signedData y ∂row x| ≤ |∫ y, signedData y ∂baseRow| := by
  unfold row
  rcases Nat.eq_zero_or_eq_succ_pred (level x) with h | h
  · rw [h, levelRow]
  · rw [h, levelRow, farRow, integral_add_measure
      (integrable_signedData_baseRow.smul_measure ENNReal.ofReal_ne_top)
      ((integrable_pairRow _ _).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_signedData_pairRow,
      ENNReal.toReal_ofReal (by norm_num)]
    simp only [smul_eq_mul, mul_zero, add_zero, abs_mul]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [abs_nonneg (∫ y, signedData y ∂baseRow)]

/-- The signed heat flow. -/
noncomputable def signedHeat : signedFlow.HeatFlow :=
  heatOfData signedData integrable_signedData_row

/-! ### The conjugate heat flow -/

/-- The terminal law `∑ 2^{-(n+1)} δ_{far n}`. -/
noncomputable def terminalLaw : Measure carrier :=
  Measure.sum fun n : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • Measure.dirac (far n)

/-- The terminal law is a probability measure. -/
instance : IsProbabilityMeasure terminalLaw := by
  constructor
  rw [terminalLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  have h : (fun n : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1))) =
      fun n => ENNReal.ofReal (1 / 2 * (1 / 2 : ℝ) ^ n) := by
    funext n
    rw [pow_succ']
  rw [h, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _), tsum_mul_left,
    tsum_geometric_two]
  norm_num

/-- The terminal law as a probability measure. -/
noncomputable def terminalProb : ProbabilityMeasure carrier := ⟨terminalLaw, inferInstance⟩

/-- The conjugate heat flow with terminal law `terminalLaw` at time one. -/
noncomputable def signedConj : signedFlow.ConjugateHeatFlow :=
  conjugateHeatFlowOfTerminal signedFlow time1 le_time1 terminalProb

/-- The conjugate heat flow at time one is the terminal law. -/
theorem signedConj_one :
    (signedConj.probability time1 : Measure carrier) = terminalLaw :=
  congrArg Subtype.val (conjugateHeatFlowOfTerminal_terminal signedFlow time1 le_time1
    terminalProb)

/-- The conjugate heat flow at time zero is the row mixture of the terminal law. -/
theorem signedConj_zero :
    (signedConj.probability time0 : Measure carrier) = rowKernel ∘ₘ terminalLaw := by
  change signedFlow.kernel time0 time1 (le_time1 time0) ∘ₘ terminalLaw =
    rowKernel ∘ₘ terminalLaw
  congr 1
  ext x : 1
  rw [signedFlow_kernel_of_lt, rowKernel_apply]

/-! ### Failure of signed backward integrability -/

/-- At time one the signed heat flow is bounded, hence integrable for the conjugate heat flow. -/
theorem integrable_signedHeat_one :
    Integrable (signedHeat.value time1) (signedConj.probability time1 : Measure carrier) := by
  rw [signedConj_one, signedHeat, heatOfData_one]
  exact Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
    |∫ y, signedData y ∂baseRow| (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact abs_integral_signedData_row_le x)

/-- The far row of index `n` sees `|u_0|` with mass at least `2^{n-1}`. -/
theorem ofReal_le_lintegral_enorm_signedData_farRow (n : ℕ) :
    ENNReal.ofReal (1 / 2 * 2 ^ n) ≤ ∫⁻ y, ‖signedData y‖ₑ ∂farRow n := by
  rw [farRow, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, pairRow,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
    lintegral_dirac, enorm_signedData_near, enorm_signedData_near]
  simp only [smul_eq_mul]
  rw [← add_mul, half_add_half, one_mul, ← ENNReal.ofReal_mul (by norm_num)]
  exact le_add_self

/-- At time zero the signed heat flow is not integrable for the conjugate heat flow. -/
theorem not_integrable_signedHeat_zero :
    ¬ Integrable (signedHeat.value time0) (signedConj.probability time0 : Measure carrier) := by
  rw [signedConj_zero, signedHeat, heatOfData_zero]
  intro hi
  have hfin : ∫⁻ y, ‖signedData y‖ₑ ∂(rowKernel ∘ₘ terminalLaw) < ∞ := hi.2
  have htop : ∫⁻ y, ‖signedData y‖ₑ ∂(rowKernel ∘ₘ terminalLaw) = ∞ := by
    rw [Measure.lintegral_bind rowKernel.aemeasurable (measurable_of_countable _).aemeasurable,
      terminalLaw, lintegral_sum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac, rowKernel_apply, smul_eq_mul]
    refine le_antisymm le_top ?_
    calc (∞ : ℝ≥0∞) = ∑' _ : ℕ, ENNReal.ofReal (1 / 4) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)).symm
      _ ≤ _ := ENNReal.tsum_le_tsum fun n => ?_
    rw [row, level_far, levelRow]
    have hq : (1 / 2 : ℝ) ^ (n + 1) * (1 / 2 * 2 ^ n) = 1 / 4 := by
      calc (1 / 2 : ℝ) ^ (n + 1) * (1 / 2 * 2 ^ n) = ((1 / 2) ^ n * 2 ^ n) * (1 / 4) := by
            ring
        _ = 1 / 4 := by
            rw [← mul_pow]
            norm_num
    calc ENNReal.ofReal (1 / 4) =
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) * ENNReal.ofReal (1 / 2 * 2 ^ n) := by
          rw [← ENNReal.ofReal_mul (by positivity), hq]
      _ ≤ _ := by
          gcongr
          exact ofReal_le_lintegral_enorm_signedData_farRow n
  rw [htop] at hfin
  exact lt_irrefl _ hfin

/-- The unrestricted backward direction of journal Proposition 3.15(d) is false: later
integrability of a signed heat flow need not give earlier integrability. -/
theorem not_forall_integrable_backward :
    ¬ ∀ (F : MetricFlow.{0} times) (u : F.HeatFlow) (μ : F.ConjugateHeatFlow) (s t : times),
      s ≤ t → Integrable (u.value t) (μ.probability t : Measure (F.Slice t)) →
        Integrable (u.value s) (μ.probability s : Measure (F.Slice s)) := fun h =>
  not_integrable_signedHeat_zero
    (h signedFlow signedHeat signedConj time0 time1 time0_lt_time1.le integrable_signedHeat_one)

/-- The printed form of journal Proposition 3.15(d), integrability at some time implies
integrability at every time, is false for signed heat flows. -/
theorem not_forall_integrable_of_exists :
    ¬ ∀ (F : MetricFlow.{0} times) (u : F.HeatFlow) (μ : F.ConjugateHeatFlow),
      (∃ t, Integrable (u.value t) (μ.probability t : Measure (F.Slice t))) →
        ∀ s, Integrable (u.value s) (μ.probability s : Measure (F.Slice s)) := fun h =>
  not_integrable_signedHeat_zero
    (h signedFlow signedHeat signedConj ⟨time1, integrable_signedHeat_one⟩ time0)

/-- The Tonelli criterion locates the failure: the time-one evolution of `|u_0|` is not
integrable, although the evolution of `u_0` is. -/
theorem not_integrable_absHeat_one :
    ¬ Integrable (fun x => ∫ y, |signedHeat.value time0 y| ∂signedFlow.kernel time0 time1
      time0_lt_time1.le x) (signedConj.probability time1 : Measure carrier) := by
  rw [← signedHeat.integrable_iff_integrable_abs_heat signedFlow signedConj time0 time1
    time0_lt_time1]
  exact not_integrable_signedHeat_zero

/-! ### A nonnegative unbounded heat flow -/

/-- The nonnegative heat flow with time-zero data `|u_0|`. -/
noncomputable def absHeat : signedFlow.HeatFlow :=
  heatOfData (fun y => |signedData y|) fun x => (integrable_signedData_row x).abs

/-- The flow `absHeat` is nonnegative at both times. -/
theorem absHeat_nonneg (t : times) (y : carrier) : 0 ≤ absHeat.value t y := by
  rcases t.property with h | h
  · have ht : t = time0 := Subtype.ext h
    subst ht
    rw [absHeat, heatOfData_zero]
    exact abs_nonneg _
  · have ht : t = time1 := Subtype.ext h
    subst ht
    rw [absHeat, heatOfData_one]
    exact integral_nonneg fun _ => abs_nonneg _

/-- The time-zero data of `absHeat` are unbounded. -/
theorem absHeat_zero_unbounded (C : ℝ) : ∃ y, C < absHeat.value time0 y := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine ⟨near (k, true), ?_⟩
  rw [absHeat, heatOfData_zero]
  simp only [signedData_near, signedValues, ite_true]
  rw [abs_of_pos (pow_pos two_pos k)]
  exact hk

/-- For the nonnegative unbounded flow `absHeat`, integrability is equivalent at the two times
(journal Proposition 3.15(d) for one-signed flows); for the conjugate flow `signedConj` both
fail. -/
theorem not_integrable_absHeat (t : times) :
    ¬ Integrable (absHeat.value t) (signedConj.probability t : Measure carrier) := by
  rw [absHeat.integrable_iff_of_nonneg signedFlow signedConj absHeat_nonneg t time0]
  intro h
  apply not_integrable_signedHeat_zero
  rw [absHeat, heatOfData_zero] at h
  rw [signedHeat, heatOfData_zero]
  exact (integrable_norm_iff (measurable_of_countable _).aestronglyMeasurable).mp
    (by simpa only [Real.norm_eq_abs] using h)

end Bamler.MetricFlow.SignedBackward
