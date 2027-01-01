/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.InstantMixingFamily
import RicciFlow.Bamler.MetricFlow.TangentFlowFullWindow
import RicciFlow.Bamler.MetricFlow.PairIntrinsicSeparation
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Tangent flows need not be unique

Journal Remark 6.23, second part (Inventiones p. 1223): the tangent flow at a point, or at
infinity, may depend on the sequence of scales `λ_k`, so it may not be unique. This file gives
explicit examples for tangent flows at a point (journal Definition 6.22).

The flow `profileFlow a` over `(-∞, 0]` is the instant-mixing flow
(`MetricFlow.instantMixingFamily`) whose slice at time `s` is the subset `{0, a s}` of the real
line with the uniform probability: one point when `a s = 0`, two points at distance `|a s|`
otherwise. Every conjugate heat kernel to an earlier time is that uniform probability.

* Rescaling the pair of the past of the point at time `0` by `c` gives, on a window
  `[-T, -δ]` where the rescaled profile `t ↦ c a(t / c²)` is `b`, a pair almost-always isometric
  to `profilePair b`; the rest of the window costs `√δ` (`tangentDistance_profileFlow_le`). The
  same holds for the rescalings of the profile pairs themselves
  (`isAEIsometricOn_shiftRescale_profilePair`).
* **Block example (the headlines).** For `A(s) = K(s) √(-s)`, with `K(s) = 1` or `2` according
  as `⌊√(-log₂(-s))⌋` is even or odd, the factor `K` is constant on blocks of growing length in
  `log₂(-s)`. Along the scales `2^{k(2k+1)}` the rescaled windows eventually lie in even blocks,
  and along `2^{(2k+1)(k+1)}` in odd blocks. So the self-similar pairs `Q₁ = profilePair (√(-t))`
  and `Q₂ = profilePair (2 √(-t))` are tangent flows at the point at time `0`
  (`isTangentFlowAlong_block_one`, `isTangentFlowAlong_block_two`). At every time `t < 0` their
  slices are two-point spaces of the different diameters `√(-t)` and `2 √(-t)`, so they are at
  positive intrinsic distance on every window `[-T, 0]` (`fDistance_selfSimilar_pos`), even after
  any parabolic rescaling of `Q₁` (`fDistance_shiftRescale_selfSimilar_pos`).
* **Discretely self-similar example.** For `a(s) = κ(s) √(-s)`, with `κ(s) = 1` or `2` according
  as the fractional part of `log₁₆ (-s)` is below `1/2` or not, the rescalings along `4^k` are
  exactly `profilePair a` and those along `2 · 4^k` exactly `profilePair (t ↦ 2 a(t / 4))`; the
  two tangent flows are at positive intrinsic distance on every window
  (`fDistance_oscillating_pos`).

Headlines: `MetricFlow.exists_isTangentFlowAt_ne` for metric flows,
`MetricFlowPair.exists_isTangentFlowAt_ne` for metric flow pairs, and
`MetricFlow.exists_isTangentFlowAlong_ne_of_discretelySelfSimilar`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace Bamler.MetricFlowPair

open MetricFlow

section TwoPoint

/-- The subset `{0, r}` of the real line: two points at distance `|r|`, or one point when
`r = 0`. -/
abbrev TwoPointSpace (r : ℝ) : Type := ↥({0, r} : Set ℝ)

/-- `{0, r}` is complete, being finite. -/
instance (r : ℝ) : CompleteSpace (TwoPointSpace r) := (Set.toFinite _).isClosed.completeSpace_coe

/-- The point `0` of `{0, r}`. -/
def TwoPointSpace.zero (r : ℝ) : TwoPointSpace r := ⟨0, Or.inl rfl⟩

/-- The point `r` of `{0, r}`. -/
def TwoPointSpace.top (r : ℝ) : TwoPointSpace r := ⟨r, Or.inr rfl⟩

/-- The uniform probability on `{0, r}` (the point mass when `r = 0`). -/
def twoPointUniform (r : ℝ) : Measure (TwoPointSpace r) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac (TwoPointSpace.zero r) + Measure.dirac (TwoPointSpace.top r))

/-- The uniform probability on `{0, r}` is a probability measure. -/
instance (r : ℝ) : IsProbabilityMeasure (twoPointUniform r) :=
  ⟨by simp [twoPointUniform, ENNReal.inv_two_add_inv_two]⟩

/-- Every point of `{0, r}` is `0` or `r`. -/
theorem TwoPointSpace.eq_zero_or_eq_top {r : ℝ} (x : TwoPointSpace r) :
    x = TwoPointSpace.zero r ∨ x = TwoPointSpace.top r := by
  rcases x with ⟨x, hx | hx⟩
  · exact Or.inl (Subtype.ext hx)
  · exact Or.inr (Subtype.ext hx)

/-- The uniform probability on `{0, r}` has full support. -/
theorem support_twoPointUniform (r : ℝ) : (twoPointUniform r).support = univ := by
  refine eq_univ_of_forall fun y => ?_
  rw [Measure.mem_support_iff_forall]
  intro U hU
  have hy := mem_of_mem_nhds hU
  simp only [twoPointUniform, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
  refine ENNReal.mul_pos (by simp) ?_
  rcases y.eq_zero_or_eq_top with rfl | rfl
  · simp [Measure.dirac_apply_of_mem hy]
  · simp [Measure.dirac_apply_of_mem hy]

/-- `{0, 0}` is a single point. -/
instance : Subsingleton (TwoPointSpace 0) :=
  ⟨fun x y => by
    rcases x.eq_zero_or_eq_top with rfl | rfl <;> rcases y.eq_zero_or_eq_top with rfl | rfl <;>
      rfl⟩

/-- Two distinct points of `{0, r}` are at distance `|r|`. -/
theorem TwoPointSpace.dist_eq_of_ne {r : ℝ} {x y : TwoPointSpace r} (h : x ≠ y) :
    dist x y = |r| := by
  rcases x.eq_zero_or_eq_top with rfl | rfl <;> rcases y.eq_zero_or_eq_top with rfl | rfl
  · exact absurd rfl h
  · simp [TwoPointSpace.zero, TwoPointSpace.top, Subtype.dist_eq, Real.dist_eq]
  · simp [TwoPointSpace.zero, TwoPointSpace.top, Subtype.dist_eq]
  · exact absurd rfl h

/-- An isometric equivalence `{0, r} ≃ {0, r'}` with `r ≠ 0` forces `|r| = |r'|`. -/
theorem TwoPointSpace.abs_eq_of_isometryEquiv {r r' : ℝ}
    (e : TwoPointSpace r ≃ᵢ TwoPointSpace r') (hr : r ≠ 0) : |r| = |r'| := by
  have hne : TwoPointSpace.zero r ≠ TwoPointSpace.top r :=
    fun h => hr (congrArg Subtype.val h).symm
  rw [← TwoPointSpace.dist_eq_of_ne hne, ← e.dist_eq,
    TwoPointSpace.dist_eq_of_ne (e.injective.ne hne)]

private theorem mul_mem_pair {c x r r' : ℝ} (hx : x ∈ ({0, r} : Set ℝ)) (h : c * r = r') :
    c * x ∈ ({0, r'} : Set ℝ) := by
  rcases hx with rfl | rfl
  · exact Or.inl (mul_zero c)
  · exact Or.inr h

private theorem div_mem_pair {c y r r' : ℝ} (hc : c ≠ 0) (hy : y ∈ ({0, r'} : Set ℝ))
    (h : c * r = r') : y / c ∈ ({0, r} : Set ℝ) := by
  rcases hy with rfl | rfl
  · exact Or.inl (zero_div c)
  · exact Or.inr (by rw [← h, mul_div_cancel_left₀ _ hc]; exact mem_singleton r)

/-- Multiplication by `c` is an isometric equivalence from `{0, r}` with distances multiplied by
`c` onto `{0, c r}`. -/
def twoPointScale (c : ℝ≥0) [NeZero c] {r r' : ℝ} (h : (c : ℝ) * r = r') :
    ScaledMetric c (TwoPointSpace r) ≃ᵢ TwoPointSpace r' where
  toFun z := ⟨c * z.val.val, mul_mem_pair z.val.2 h⟩
  invFun y := ScaledMetric.mk ⟨y.val / c, div_mem_pair (NNReal.coe_ne_zero.mpr (NeZero.ne c)) y.2 h⟩
  left_inv z := by
    ext
    simp [mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.mpr (NeZero.ne c))]
  right_inv y := by
    ext
    simp [mul_div_cancel₀ _ (NNReal.coe_ne_zero.mpr (NeZero.ne c))]
  isometry_toFun := Isometry.of_dist_eq fun z w => by
    change dist ((c : ℝ) * z.val.val) ((c : ℝ) * w.val.val) = (c : ℝ) * dist z.val.val w.val.val
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg c.coe_nonneg]

/-- Scaling carries the transported uniform probability on `{0, r}` to the uniform probability
on `{0, c r}`. -/
theorem map_twoPointScale (c : ℝ≥0) [NeZero c] {r r' : ℝ} (h : (c : ℝ) * r = r') :
    ((twoPointUniform r).map ScaledMetric.mk).map (twoPointScale c h) = twoPointUniform r' := by
  have hm : Measurable (twoPointScale c h ∘ (ScaledMetric.mk : TwoPointSpace r → _)) :=
    (twoPointScale c h).continuous.measurable.comp ScaledMetric.measurable_mk
  rw [Measure.map_map (twoPointScale c h).continuous.measurable ScaledMetric.measurable_mk,
    twoPointUniform, Measure.map_smul _ hm.aemeasurable, Measure.map_add _ _ hm,
    Measure.map_dirac' hm, Measure.map_dirac' hm, twoPointUniform]
  congr 3
  · exact Subtype.ext (mul_zero _)
  · exact Subtype.ext h

end TwoPoint

private theorem map_trans_eq {α β γ : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
    [MetricSpace β] [MeasurableSpace β] [BorelSpace β] [MetricSpace γ] [MeasurableSpace γ]
    [BorelSpace γ] (e₁ : α ≃ᵢ β) (e₂ : β ≃ᵢ γ) {μ : Measure α} {ν : Measure β}
    (h : μ.map e₁ = ν) : μ.map (e₁.trans e₂) = ν.map e₂ := by
  rw [← h, Measure.map_map e₂.continuous.measurable e₁.continuous.measurable]
  rfl

section Profile

/-- The instant-mixing flow over `(-∞, 0]` with slice `{0, a s}` and the uniform probability at
every time `s`. -/
def profileFlow (a : ℝ → ℝ) : MetricFlow.{0} (Iic (0 : ℝ)) :=
  instantMixingFamily (X := fun s : Iic (0 : ℝ) => TwoPointSpace (a s))
    fun s => twoPointUniform (a s)

/-- The metric flow pair of `profileFlow a`, defined at every time of `(-∞, 0]`. -/
def profilePair (a : ℝ → ℝ) : MetricFlowPair.{0} (Iic (0 : ℝ)) :=
  instantMixingFamilyPair (X := fun s : Iic (0 : ℝ) => TwoPointSpace (a s))
    (fun s => twoPointUniform (a s)) fun s => support_twoPointUniform (a s)

/-- The flow of the profile pair is the profile flow. -/
@[simp] theorem profilePair_flow (a : ℝ → ℝ) : (profilePair a).flow = profileFlow a := rfl

/-- The profile pair is defined at every time of `(-∞, 0]`. -/
@[simp] theorem profilePair_times (a : ℝ → ℝ) : (profilePair a).times = Iic 0 := rfl

/-- The time `0` of `(-∞, 0]`. -/
abbrev profileTime : Iic (0 : ℝ) := ⟨0, self_mem_Iic⟩

/-- The point `0` of the slice `{0, a 0}` at time `0`. -/
def profileBase (a : ℝ → ℝ) : (profileFlow a).Slice profileTime := TwoPointSpace.zero (a 0)

/-- The profile flow mixes instantly to its uniform probabilities. -/
theorem profileFlow_isInstantMixing (a : ℝ → ℝ) :
    (profileFlow a).IsInstantMixing fun s => twoPointUniform (a s) :=
  instantMixingFamily_isInstantMixing _

/-- The profile pair lies in `𝔽^*_{(-∞,0]}` when `a 0 = 0`: its slice at `0` is one point. -/
theorem hasSingletonSlice_profilePair {a : ℝ → ℝ} (ha : a 0 = 0) :
    (profilePair a).HasSingletonSlice 0 := by
  refine ⟨self_mem_Iic, ?_⟩
  change Subsingleton (TwoPointSpace (a 0))
  rw [ha]
  infer_instance

/-- The parabolic rescaling `t ↦ c a(t / c²)` of a profile. -/
def rescaledProfile (c : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ := c * a (t / c ^ 2)

/-- **Quantitative tangent comparison of profile flows.** If the rescaled profile
`t ↦ c a(t / c²)` agrees with `b` on `[-T, -δ]`, `δ > 0`, then the tangent distance at scale `c`
and depth `T` between `profileFlow a` at its point at time `0` and `profilePair b` is at most
`√δ`: on `[-T, -δ]` the rescaled pair of the past and `profilePair b` are almost-always
isometric, and the rest of the window has volume at most `δ`. -/
theorem tangentDistance_profileFlow_le (a b : ℝ → ℝ) (c : ℝ≥0) [NeZero c] {T δ : ℝ}
    (hδ : 0 < δ) (hab : ∀ t ∈ Icc (-T) (-δ), (c : ℝ) * a (t / (c : ℝ) ^ 2) = b t) :
    (profileFlow a).tangentDistance profileTime (profileBase a) (profilePair b) c T ≤
      ENNReal.ofReal (Real.sqrt δ) := by
  set R := (profileFlow a).pointedPastPair profileTime (profileBase a) with hR
  set P := R.shiftRescale (profileTime : ℝ) c with hPdef
  set Q := profilePair b
  set W : Set ℝ := Icc (-T) (-δ) with hW
  have hpre (t : ℝ) : (t - -((c : ℝ) ^ 2 * (profileTime : ℝ))) / (c : ℝ) ^ 2 =
      t / (c : ℝ) ^ 2 := by simp
  have hc2 : (0 : ℝ) < (c : ℝ) ^ 2 := sq_scale_pos
  have hWP : W ⊆ P.times := fun t ht => by
    change (t - -((c : ℝ) ^ 2 * (profileTime : ℝ))) / (c : ℝ) ^ 2 ∈ Iic 0 ∩ Iio 0
    rw [hpre]
    have : t / (c : ℝ) ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith [ht.2]) hc2
    exact ⟨this.le, this⟩
  have hWQ : W ⊆ Q.times := fun t ht => show t ≤ 0 by linarith [ht.2]
  have hA : pastWindow (Iic 0 ∩ Iic (profileTime : ℝ)) (profileTime : ℝ) c T = Icc (-T) 0 :=
    pastWindow_eq_Icc fun t ht => ⟨ht.2, ht.2⟩
  have hWA : W ⊆ pastWindow (Iic 0 ∩ Iic (profileTime : ℝ)) (profileTime : ℝ) c T := by
    rw [hA]
    exact Icc_subset_Icc_right (by linarith)
  have hP : P.IsInstantMixing :=
    ((profileFlow_isInstantMixing a).isInstantMixing_pointedPastPair _ _).parabolicRescale c _
  have hQ : Q.IsInstantMixing := isInstantMixing_instantMixingFamilyPair _ _
  have he : ∀ t : W, ∃ e : P.flow.Slice ⟨t, hWP t.2⟩ ≃ᵢ Q.flow.Slice ⟨t, hWQ t.2⟩,
      (P.conjugate.probability ⟨t, hWP t.2⟩ : Measure _).map e =
        Q.conjugate.probability ⟨t, hWQ t.2⟩ := fun t => by
    let t' : parabolicTimes R.times c (-((c : ℝ) ^ 2 * (profileTime : ℝ))) := ⟨t, hWP t.2⟩
    obtain ⟨e₁, he₁⟩ := (profileFlow_isInstantMixing a).exists_pointedPastPair_slice
      (fun s => support_twoPointUniform (a s)) profileTime (profileBase a) (parabolicPreTime t')
    obtain ⟨e₂, he₂⟩ := MetricFlow.exists_parabolicRescale_slice R.conjugate c _ t' e₁ he₁
    have h : (c : ℝ) * a (parabolicPreTime t' : ℝ) = b t := by
      rw [coe_parabolicPreTime, hpre]
      exact hab t t.2
    exact ⟨e₂.trans (twoPointScale c h), (map_trans_eq e₂ _ he₂).trans (map_twoPointScale c h)⟩
  have h0 : fDistanceOn P Q W ∅ = 0 := by
    rw [← fDistance_restrict_eq_fDistanceOn (hWA.trans (pastWindow_subset_domain _ _ _ _))
      (hWQ.trans Q.subset)]
    exact fDistance_restrict_eq_zero_of_isInstantMixing P Q hP hQ hWP hWQ _ _
      (empty_subset _) he
  have hvol : volume (pastWindow (Iic 0 ∩ Iic (profileTime : ℝ)) (profileTime : ℝ) c T \ W) ≤
      ENNReal.ofReal δ := by
    rw [hA]
    refine (measure_mono (t := Ioc (-δ) 0) fun t ht => ?_).trans ?_
    · exact ⟨not_le.mp fun h => ht.2 ⟨ht.1.1, h⟩, ht.1.2⟩
    · rw [Real.volume_Ioc, zero_sub, neg_neg]
  have hfin := (hvol.trans_lt ENNReal.ofReal_lt_top).ne
  rw [tangentDistance_eq_pastTangentDistance, pastTangentDistance_eq_fDistanceOn]
  refine (fDistanceOn_le_add_sqrt hWA (by rw [hA]; exact measurableSet_Icc.nullMeasurableSet)
    hfin).trans ?_
  rw [h0, zero_add]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  exact ENNReal.toReal_le_of_le_ofReal hδ.le hvol

/-- **Exact tangent comparison of profile flows.** If the rescaled profile `t ↦ c a(t / c²)` is
`b` before time `0`, the tangent distance at scale `c` and every depth between `profileFlow a`
at its point at time `0` and `profilePair b` vanishes. -/
theorem tangentDistance_profileFlow_eq_zero (a b : ℝ → ℝ) (c : ℝ≥0) [NeZero c] (T : ℝ)
    (hab : ∀ t < 0, (c : ℝ) * a (t / (c : ℝ) ^ 2) = b t) :
    (profileFlow a).tangentDistance profileTime (profileBase a) (profilePair b) c T = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  have hε' : (0 : ℝ) < (ε : ℝ) := hε
  refine (tangentDistance_profileFlow_le a b c (pow_pos hε' 2)
    fun t ht => hab t (by linarith [ht.2, pow_pos hε' 2])).trans ?_
  rw [Real.sqrt_sq hε'.le, ENNReal.ofReal_coe_nnreal, zero_add]

/-- **Tangent flows of profile flows.** If `b 0 = 0` and every rescaled profile
`t ↦ λ_k a(t / λ_k²)` is `b` before time `0`, then `profilePair b` is a tangent flow of
`profileFlow a` at its point at time `0` along the scales `λ_k`. -/
theorem isTangentFlowAlong_profileFlow (a b : ℝ → ℝ) (scale : ℕ → ℝ≥0) [∀ k, NeZero (scale k)]
    (hb : b 0 = 0) (hab : ∀ k, ∀ t < 0, (scale k : ℝ) * a (t / (scale k : ℝ) ^ 2) = b t) :
    (profileFlow a).IsTangentFlowAlong profileTime (profileBase a) (profilePair b) scale :=
  ⟨hasSingletonSlice_profilePair hb,
    fun T _ => tendsto_const_nhds.congr fun k =>
      (tangentDistance_profileFlow_eq_zero a b (scale k) T (hab k)).symm,
    fun _ _ => tendsto_volume_diff_tangentWindow (Eventually.of_forall fun _ _ ht => ht.2)⟩

/-- **Profile pairs with different diameters are far apart.** If `|a t| ≠ |b t|` and `a t ≠ 0`
at every time `t < 0`, then on every window `[-T, 0]`, `T > 0`, the profile pairs are not
almost-always isometric: their intrinsic distance is positive. -/
theorem fDistance_profilePair_pos {a b : ℝ → ℝ} (hab : ∀ t < 0, |a t| ≠ |b t|)
    (ha : ∀ t < 0, a t ≠ 0) {T : ℝ} (hT : 0 < T) :
    0 < fDistance ((profilePair a).restrict (Icc_subset_Iic_self : Icc (-T) 0 ⊆ Iic 0))
      ((profilePair b).restrict (Icc_subset_Iic_self : Icc (-T) 0 ⊆ Iic 0)) ∅ := by
  refine pos_iff_ne_zero.mpr fun h => ?_
  obtain ⟨φ, -⟩ := isAEIsometricOn_of_fDistance_eq_zero _ _ h
  obtain ⟨t, htφ, ht0⟩ : ∃ t ∈ φ.times, t ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have hsub : Ico (-T) 0 ⊆ (Icc (-T) 0 ∩ Iic 0) \ φ.times := fun s hs =>
      ⟨⟨Ico_subset_Icc_self hs, hs.2.le⟩, fun hsφ => hs.2.ne (hcon s hsφ)⟩
    have hnull := measure_mono_null hsub φ.null_left
    rw [Real.volume_Ico, ENNReal.ofReal_eq_zero] at hnull
    linarith
  have ht : t < 0 := lt_of_le_of_ne (φ.subset_left htφ).1.2 ht0
  exact hab t ht
    (TwoPointSpace.abs_eq_of_isometryEquiv (r := a t) (r' := b t) (φ.iso.slice ⟨t, htφ⟩)
      (ha t ht))

/-- Rescaling a profile `κ(s) √(-s)` by `c > 0` keeps the factor `√(-t)` and moves `κ`. -/
theorem rescaledProfile_of_mul_sqrt {A κ : ℝ → ℝ} (hA : ∀ s, A s = κ s * Real.sqrt (-s))
    {c : ℝ} (hc : 0 < c) (t : ℝ) :
    rescaledProfile c A t = κ (t / c ^ 2) * Real.sqrt (-t) := by
  rw [rescaledProfile, hA, ← neg_div, Real.sqrt_div' _ (sq_nonneg c), Real.sqrt_sq hc.le]
  field_simp

/-- The rescaled ambient time set of `(-∞, 0]` based at `0` contains `(-∞, 0]`. -/
theorem Iic_zero_subset_parabolicTimes (c : ℝ≥0) :
    Iic (0 : ℝ) ⊆ parabolicTimes (Iic 0) c (-((c : ℝ) ^ 2 * 0)) := fun t ht => by
  change (t - -((c : ℝ) ^ 2 * 0)) / (c : ℝ) ^ 2 ≤ 0
  rw [mul_zero, neg_zero, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg ht (sq_nonneg _)

/-- **Rescaling profile pairs.** On every window of `(-∞, 0]`, the parabolic rescaling by `c` of
`profilePair a`, based at time `0`, is almost-always isometric to the profile pair of the rescaled
profile `t ↦ c a(t / c²)`. -/
theorem isAEIsometricOn_shiftRescale_profilePair (a : ℝ → ℝ) (c : ℝ≥0) [NeZero c] {W : Set ℝ}
    (hW : W ⊆ Iic 0) :
    (((profilePair a).shiftRescale 0 c).restrict
        (hW.trans (Iic_zero_subset_parabolicTimes c))).IsAEIsometricOn
      ((profilePair (rescaledProfile c a)).restrict hW) W := by
  set P := (profilePair a).shiftRescale 0 c
  set Q := profilePair (rescaledProfile c a)
  have hWP : W ⊆ P.times := hW.trans (Iic_zero_subset_parabolicTimes c)
  have hP : P.IsInstantMixing :=
    (isInstantMixing_instantMixingFamilyPair _ _).parabolicRescale c _
  have hQ : Q.IsInstantMixing := isInstantMixing_instantMixingFamilyPair _ _
  refine isAEIsometricOn_restrict_of_isInstantMixing P Q hP hQ hWP hW fun t => ?_
  let t' : parabolicTimes (profilePair a).times c (-((c : ℝ) ^ 2 * 0)) := ⟨t, hWP t.2⟩
  obtain ⟨e₂, he₂⟩ := MetricFlow.exists_parabolicRescale_slice (profilePair a).conjugate c _ t'
    (IsometryEquiv.refl _) Measure.map_id
  have hpre (s : ℝ) : (s - -((c : ℝ) ^ 2 * 0)) / (c : ℝ) ^ 2 = s / (c : ℝ) ^ 2 := by simp
  have h : (c : ℝ) * a (parabolicPreTime t' : ℝ) = rescaledProfile c a t := by
    rw [coe_parabolicPreTime, hpre]
    rfl
  exact ⟨e₂.trans (twoPointScale c h), (map_trans_eq e₂ _ he₂).trans (map_twoPointScale c h)⟩

end Profile

section Oscillating

/-- The oscillation factor: `1` when the fractional part of `log₁₆ (-s)` is below `1/2`, and `2`
otherwise. -/
def oscillation (s : ℝ) : ℝ := if Int.fract (Real.logb 16 (-s)) < 1 / 2 then 1 else 2

/-- The discretely self-similar profile `a(s) = κ(s) √(-s)`. -/
def oscillatingProfile (s : ℝ) : ℝ := oscillation s * Real.sqrt (-s)

/-- The oscillation factor is positive. -/
theorem oscillation_pos (s : ℝ) : 0 < oscillation s := by
  unfold oscillation
  split <;> norm_num

/-- Rescaling the profile by `c > 0` keeps the factor `√(-t)` and moves the oscillation. -/
theorem rescaledProfile_oscillating {c : ℝ} (hc : 0 < c) (t : ℝ) :
    rescaledProfile c oscillatingProfile t = oscillation (t / c ^ 2) * Real.sqrt (-t) :=
  rescaledProfile_of_mul_sqrt (fun _ => rfl) hc t

private theorem logb_sixteen_div {s d : ℝ} (hs : s ≠ 0) (hd : d ≠ 0) :
    Real.logb 16 (-(s / d)) = Real.logb 16 (-s) - Real.logb 16 d := by
  rw [← neg_div, Real.logb_div (neg_ne_zero.mpr hs) hd]

/-- The oscillation is invariant under `s ↦ s / 16^k`. -/
theorem oscillation_div_sixteen_pow (s : ℝ) (k : ℕ) : oscillation (s / 16 ^ k) = oscillation s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  unfold oscillation
  rw [logb_sixteen_div hs (pow_ne_zero _ (by norm_num)), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, Int.fract_sub_natCast]

/-- The oscillation flips under `s ↦ s / 4` at every time `s ≠ 0`. -/
theorem oscillation_div_four_ne {s : ℝ} (hs : s ≠ 0) : oscillation (s / 4) ≠ oscillation s := by
  have h4 : Real.logb 16 4 = 1 / 2 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.logb, Real.log_pow]
    have : Real.log 4 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
    field_simp
    norm_num
  unfold oscillation
  rw [logb_sixteen_div hs (by norm_num), h4]
  set x := Real.logb 16 (-s)
  have hx0 := Int.fract_nonneg x
  have hx1 := Int.fract_lt_one x
  by_cases hlt : Int.fract x < 1 / 2
  · have hf : Int.fract (x - 1 / 2) = Int.fract x + 1 / 2 := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, ⌊x⌋ - 1, ?_⟩
      push_cast
      linarith [Int.self_sub_fract x]
    have hn : ¬ Int.fract x + 1 / 2 < 1 / 2 := by linarith
    rw [hf]
    norm_num [hn, hlt]
  · have hf : Int.fract (x - 1 / 2) = Int.fract x - 1 / 2 := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, ⌊x⌋, ?_⟩
      linarith [Int.self_sub_fract x]
    have hp : Int.fract x - 1 / 2 < 1 / 2 := by linarith
    rw [hf]
    norm_num [hp, hlt]

/-- The scales `4^k`. -/
def fourPowScale (k : ℕ) : ℝ≥0 := 4 ^ k

/-- The scales `4^k` are nonzero. -/
instance (k : ℕ) : NeZero (fourPowScale k) := ⟨pow_ne_zero _ (by norm_num)⟩

/-- The scales `2 · 4^k`. -/
def twoFourPowScale (k : ℕ) : ℝ≥0 := 2 * 4 ^ k

/-- The scales `2 · 4^k` are nonzero. -/
instance (k : ℕ) : NeZero (twoFourPowScale k) :=
  ⟨mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))⟩

/-- The scales `4^k` tend to infinity. -/
theorem tendsto_fourPowScale : Tendsto (fun k => (fourPowScale k : ℝ)) atTop atTop := by
  simp only [fourPowScale, NNReal.coe_pow, NNReal.coe_ofNat]
  exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

/-- The scales `2 · 4^k` tend to infinity. -/
theorem tendsto_twoFourPowScale : Tendsto (fun k => (twoFourPowScale k : ℝ)) atTop atTop := by
  simp only [twoFourPowScale, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop (by norm_num)

/-- The profile is invariant under the rescalings by `4^k`. -/
theorem rescaledProfile_fourPowScale (k : ℕ) (t : ℝ) :
    rescaledProfile (fourPowScale k) oscillatingProfile t = oscillatingProfile t := by
  have hc : (0 : ℝ) < (fourPowScale k : ℝ) := by
    simp only [fourPowScale, NNReal.coe_pow, NNReal.coe_ofNat]; positivity
  rw [rescaledProfile_oscillating hc]
  have hsq : (fourPowScale k : ℝ) ^ 2 = 16 ^ k := by
    simp only [fourPowScale, NNReal.coe_pow, NNReal.coe_ofNat]
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [hsq, oscillation_div_sixteen_pow]
  rfl

/-- The rescalings by `2 · 4^k` of the profile are all its rescaling by `2`. -/
theorem rescaledProfile_twoFourPowScale (k : ℕ) (t : ℝ) :
    rescaledProfile (twoFourPowScale k) oscillatingProfile t =
      rescaledProfile 2 oscillatingProfile t := by
  have hc : (0 : ℝ) < (twoFourPowScale k : ℝ) := by
    simp only [twoFourPowScale, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat]; positivity
  rw [rescaledProfile_oscillating hc, rescaledProfile_oscillating two_pos]
  have hsq : t / (twoFourPowScale k : ℝ) ^ 2 = t / 2 ^ 2 / 16 ^ k := by
    simp only [twoFourPowScale, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat]
    rw [div_div, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  rw [hsq, oscillation_div_sixteen_pow]

/-- **First tangent flow.** `Q₁ = profilePair a`, for the discretely self-similar profile `a`, is
a tangent flow of `profileFlow a` at its point at time `0` along the scales `4^k → ∞`. -/
theorem isTangentFlowAlong_oscillating_four :
    (profileFlow oscillatingProfile).IsTangentFlowAlong profileTime
      (profileBase oscillatingProfile) (profilePair oscillatingProfile) fourPowScale :=
  isTangentFlowAlong_profileFlow _ _ _ (by simp [oscillatingProfile])
    fun k t _ => rescaledProfile_fourPowScale k t

/-- **Second tangent flow.** `Q₂ = profilePair b`, for `b(t) = 2 a(t / 4)`, is a tangent flow of
`profileFlow a` at its point at time `0` along the scales `2 · 4^k → ∞`. -/
theorem isTangentFlowAlong_oscillating_two :
    (profileFlow oscillatingProfile).IsTangentFlowAlong profileTime
      (profileBase oscillatingProfile) (profilePair (rescaledProfile 2 oscillatingProfile))
      twoFourPowScale :=
  isTangentFlowAlong_profileFlow _ _ _ (by simp [rescaledProfile, oscillatingProfile])
    fun k t _ => rescaledProfile_twoFourPowScale k t

/-- **The two tangent flows differ.** On every window `[-T, 0]`, `T > 0`, the pairs
`profilePair a` and `profilePair b` are at positive intrinsic distance: at each time `t < 0` their
slices are two-point spaces of the different diameters `κ(t) √(-t)` and `κ(t / 4) √(-t)`. -/
theorem fDistance_oscillating_pos {T : ℝ} (hT : 0 < T) :
    0 < fDistance ((profilePair oscillatingProfile).restrict
        (Icc_subset_Iic_self : Icc (-T) 0 ⊆ Iic 0))
      ((profilePair (rescaledProfile 2 oscillatingProfile)).restrict
        (Icc_subset_Iic_self : Icc (-T) 0 ⊆ Iic 0)) ∅ := by
  refine fDistance_profilePair_pos (fun t ht => ?_) (fun t ht => ?_) hT
  · have hs : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr (neg_pos.mpr ht)
    rw [rescaledProfile_oscillating two_pos, oscillatingProfile,
      abs_of_pos (mul_pos (oscillation_pos _) hs), abs_of_pos (mul_pos (oscillation_pos _) hs)]
    intro h
    have h' := mul_right_cancel₀ hs.ne' h
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at h'
    exact oscillation_div_four_ne ht.ne h'.symm
  · exact (mul_pos (oscillation_pos t) (Real.sqrt_pos.mpr (neg_pos.mpr ht))).ne'

end Oscillating

section Block

/-- The block factor: `1` or `2` according as `⌊√(-log₂(-s))⌋` is even or odd. It is constant on
each block `-log₂(-s) ∈ [n², (n + 1)²)`, whose length `2n + 1` grows. -/
def blockFactor (s : ℝ) : ℝ := if Even ⌊Real.sqrt (-Real.logb 2 (-s))⌋₊ then 1 else 2

/-- The block profile `A(s) = K(s) √(-s)`. -/
def blockProfile (s : ℝ) : ℝ := blockFactor s * Real.sqrt (-s)

/-- The self-similar profile `κ √(-s)`. -/
def selfSimilarProfile (κ s : ℝ) : ℝ := κ * Real.sqrt (-s)

/-- Every rescaling of a self-similar profile is the profile itself. -/
theorem rescaledProfile_selfSimilarProfile (κ : ℝ) {c : ℝ} (hc : 0 < c) :
    rescaledProfile c (selfSimilarProfile κ) = selfSimilarProfile κ :=
  funext fun t => rescaledProfile_of_mul_sqrt (κ := fun _ => κ) (fun _ => rfl) hc t

/-- **The block bookkeeping.** Rescaled by `2^m` with `n² + n = 2m`, the window `[-T, -δ]` lies
in the `n`-th block once `n ≥ log₂ T` and `n + 1 > -log₂ δ`: there the block factor is `1` or `2`
according to the parity of `n`. -/
theorem blockFactor_div_sq {n m : ℕ} (hnm : n ^ 2 + n = 2 * m) {T δ t : ℝ} (hδ : 0 < δ)
    (hT : Real.logb 2 T ≤ n) (hδn : -Real.logb 2 δ < n + 1) (ht : t ∈ Icc (-T) (-δ)) :
    blockFactor (t / ((2 : ℝ) ^ m) ^ 2) = if Even n then 1 else 2 := by
  have hpos : 0 < -t := by linarith [ht.2]
  have hc : ((2 : ℝ) ^ m) ^ 2 = 2 ^ (n ^ 2 + n) := by rw [← pow_mul, hnm, mul_comm]
  have hlog : -Real.logb 2 (-(t / ((2 : ℝ) ^ m) ^ 2)) =
      ((n : ℝ) ^ 2 + n) - Real.logb 2 (-t) := by
    rw [hc, ← neg_div, Real.logb_div hpos.ne' (by positivity), Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one]
    push_cast
    ring
  have h1 : Real.logb 2 (-t) ≤ Real.logb 2 T :=
    Real.logb_le_logb_of_le one_lt_two hpos (by linarith [ht.1])
  have h2 : Real.logb 2 δ ≤ Real.logb 2 (-t) :=
    Real.logb_le_logb_of_le one_lt_two hδ (by linarith [ht.2])
  have hfl : ⌊Real.sqrt (-Real.logb 2 (-(t / ((2 : ℝ) ^ m) ^ 2)))⌋₊ = n := by
    rw [hlog, Nat.floor_eq_iff (Real.sqrt_nonneg _)]
    constructor
    · rw [Real.le_sqrt (Nat.cast_nonneg n) (by nlinarith)]
      linarith
    · rw [Real.sqrt_lt' (by positivity)]
      nlinarith
  rw [blockFactor, hfl]

/-- The scales `2^{m_k}`. -/
def powTwoScale (m : ℕ → ℕ) (k : ℕ) : ℝ≥0 := 2 ^ m k

/-- The scales `2^{m_k}` are nonzero. -/
instance (m : ℕ → ℕ) (k : ℕ) : NeZero (powTwoScale m k) := ⟨pow_ne_zero _ two_ne_zero⟩

/-- The scales `2^{m_k}` tend to infinity when `m_k` does. -/
theorem tendsto_powTwoScale {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun k => (powTwoScale m k : ℝ)) atTop atTop := by
  simp only [powTwoScale, NNReal.coe_pow, NNReal.coe_ofNat]
  exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hm

/-- The exponents `k (2k + 1)` of the even-block scales: `(2k)² + 2k = 2 k (2k + 1)`. -/
def evenBlockExp (k : ℕ) : ℕ := k * (2 * k + 1)

/-- The exponents `(2k + 1)(k + 1)` of the odd-block scales:
`(2k + 1)² + (2k + 1) = 2 (2k + 1)(k + 1)`. -/
def oddBlockExp (k : ℕ) : ℕ := (2 * k + 1) * (k + 1)

/-- The even-block exponents tend to infinity. -/
theorem tendsto_evenBlockExp : Tendsto evenBlockExp atTop atTop :=
  tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k (by omega)) tendsto_id

/-- The odd-block exponents tend to infinity. -/
theorem tendsto_oddBlockExp : Tendsto oddBlockExp atTop atTop :=
  tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (Nat.le_mul_of_pos_left (k + 1) (by omega)))
    tendsto_id

/-- **Tangent flows of the block flow.** If `n_k → ∞`, `n_k² + n_k = 2 m_k` and the factor of
the `n_k`-th block is always `κ`, then the self-similar pair `profilePair (κ √(-t))` is a
tangent flow of `profileFlow A`, for the block profile `A`, at its point at time `0` along the
scales `2^{m_k}`. -/
theorem isTangentFlowAlong_block {n m : ℕ → ℕ} (hnm : ∀ k, n k ^ 2 + n k = 2 * m k)
    (hn : Tendsto n atTop atTop) {κ : ℝ} (hκ : ∀ k, (if Even (n k) then (1 : ℝ) else 2) = κ) :
    (profileFlow blockProfile).IsTangentFlowAlong profileTime (profileBase blockProfile)
      (profilePair (selfSimilarProfile κ)) (powTwoScale m) := by
  refine ⟨hasSingletonSlice_profilePair (by simp [selfSimilarProfile]), fun T _ => ?_,
    fun _ _ => tendsto_volume_diff_tangentWindow (Eventually.of_forall fun _ _ ht => ht.2)⟩
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ => le_top
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
  have hδ : 0 < ε.toReal ^ 2 := pow_pos hεr 2
  filter_upwards [hn.eventually_ge_atTop
    ⌈max (Real.logb 2 T) (-Real.logb 2 (ε.toReal ^ 2))⌉₊] with k hk
  have hk' : max (Real.logb 2 T) (-Real.logb 2 (ε.toReal ^ 2)) ≤ n k :=
    (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hc : (powTwoScale m k : ℝ) = (2 : ℝ) ^ m k := by
    simp only [powTwoScale, NNReal.coe_pow, NNReal.coe_ofNat]
  refine (tangentDistance_profileFlow_le _ _ _ hδ fun t ht => ?_).trans ?_
  · change rescaledProfile _ blockProfile t = _
    rw [rescaledProfile_of_mul_sqrt (A := blockProfile) (κ := blockFactor) (fun _ => rfl)
      (show (0 : ℝ) < (powTwoScale m k : ℝ) by rw [hc]; positivity), hc,
      blockFactor_div_sq (hnm k) hδ ((le_max_left _ _).trans hk')
        (by linarith [le_max_right (Real.logb 2 T) (-Real.logb 2 (ε.toReal ^ 2))]) ht, hκ k]
    rfl
  · rw [Real.sqrt_sq hεr.le, ENNReal.ofReal_toReal hεt]

/-- **First tangent flow.** Along the even blocks `n_k = 2k`, i.e. the scales `2^{k(2k+1)}`,
the self-similar pair `profilePair (√(-t))` is a tangent flow of the block flow. -/
theorem isTangentFlowAlong_block_one :
    (profileFlow blockProfile).IsTangentFlowAlong profileTime (profileBase blockProfile)
      (profilePair (selfSimilarProfile 1)) (powTwoScale evenBlockExp) :=
  isTangentFlowAlong_block (n := fun k => 2 * k) (fun k => by simp only [evenBlockExp]; ring)
    (tendsto_atTop_mono (fun k => show k ≤ 2 * k by omega) tendsto_id)
    fun k => by simp

/-- **Second tangent flow.** Along the odd blocks `n_k = 2k + 1`, i.e. the scales
`2^{(2k+1)(k+1)}`, the self-similar pair `profilePair (2 √(-t))` is a tangent flow of the block
flow. -/
theorem isTangentFlowAlong_block_two :
    (profileFlow blockProfile).IsTangentFlowAlong profileTime (profileBase blockProfile)
      (profilePair (selfSimilarProfile 2)) (powTwoScale oddBlockExp) :=
  isTangentFlowAlong_block (n := fun k => 2 * k + 1) (fun k => by simp only [oddBlockExp]; ring)
    (tendsto_atTop_mono (fun k => show k ≤ 2 * k + 1 by omega) tendsto_id)
    fun k => by simp

/-- **The two self-similar tangent flows differ.** On every window `[-T, 0]`, `T > 0`, the pairs
`profilePair (√(-t))` and `profilePair (2 √(-t))` are at positive intrinsic distance. -/
theorem fDistance_selfSimilar_pos {T : ℝ} (hT : 0 < T) :
    0 < fDistance ((profilePair (selfSimilarProfile 1)).restrict
        (Icc_subset_Iic_self : Icc (-T) 0 ⊆ Iic 0))
      ((profilePair (selfSimilarProfile 2)).restrict
        (Icc_subset_Iic_self : Icc (-T) 0 ⊆ Iic 0)) ∅ := by
  refine fDistance_profilePair_pos (fun t ht => ?_) (fun t ht => ?_) hT
  · have hs : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr (neg_pos.mpr ht)
    rw [selfSimilarProfile, selfSimilarProfile, abs_of_pos (mul_pos one_pos hs),
      abs_of_pos (mul_pos two_pos hs)]
    intro h
    linarith
  · exact (mul_pos one_pos (Real.sqrt_pos.mpr (neg_pos.mpr ht))).ne'

/-- **The two self-similar tangent flows are not rescalings of each other.** For every scale
`c`, the parabolic rescaling by `c` of `profilePair (√(-t))`, based at time `0`, is at positive
intrinsic distance from `profilePair (2 √(-t))` on every window `[-T, 0]`, `T > 0`. -/
theorem fDistance_shiftRescale_selfSimilar_pos (c : ℝ≥0) [NeZero c] {T : ℝ} (hT : 0 < T) :
    0 < fDistance (((profilePair (selfSimilarProfile 1)).shiftRescale 0 c).restrict
        ((Icc_subset_Iic_self : Icc (-T) 0 ⊆ Iic 0).trans (Iic_zero_subset_parabolicTimes c)))
      ((profilePair (selfSimilarProfile 2)).restrict
        (Icc_subset_Iic_self : Icc (-T) 0 ⊆ Iic 0)) ∅ := by
  have h := ((isAEIsometricOn_shiftRescale_profilePair (selfSimilarProfile 1) c
    (Icc_subset_Iic_self : Icc (-T) 0 ⊆ Iic 0)).mono (empty_subset _)).fDistance_eq_left
      ((profilePair (selfSimilarProfile 2)).restrict Icc_subset_Iic_self)
  rw [h, rescaledProfile_selfSimilarProfile 1
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne c)))]
  exact fDistance_selfSimilar_pos hT

end Block

/-- **Journal Remark 6.23: tangent flows need not be unique** (Inventiones p. 1223), for metric
flow pairs. There are a metric flow pair over `(-∞, 0]`, a point `x₀` at time `0`, and two pairs
`Q₁, Q₂ ∈ 𝔽^*_{(-∞,0]}` that are tangent flows at `x₀` (journal Definition 6.22, along scales
`λ_k → ∞`) but are at positive intrinsic distance on every window `[-T, 0]`, even after any
parabolic rescaling of `Q₁`: the tangent flow depends on the sequence of scales. -/
theorem exists_isTangentFlowAt_ne :
    ∃ (P : MetricFlowPair.{0} (Iic (0 : ℝ))) (t₀ : P.times) (x₀ : P.flow.Slice t₀)
      (Q₁ Q₂ : MetricFlowPair.{0} (Iic (0 : ℝ))),
      P.IsTangentFlowAt t₀ x₀ Q₁ ∧ P.IsTangentFlowAt t₀ x₀ Q₂ ∧
      (∀ T : ℝ, 0 < T → 0 < fDistance (Q₁.restrict (Icc_subset_Iic_self : Icc (-T) 0 ⊆ Iic 0))
        (Q₂.restrict (Icc_subset_Iic_self : Icc (-T) 0 ⊆ Iic 0)) ∅) ∧
      ∀ (c : ℝ≥0) [NeZero c] (T : ℝ), 0 < T → 0 < fDistance ((Q₁.shiftRescale 0 c).restrict
          ((Icc_subset_Iic_self : Icc (-T) 0 ⊆ Iic 0).trans (Iic_zero_subset_parabolicTimes c)))
        (Q₂.restrict (Icc_subset_Iic_self : Icc (-T) 0 ⊆ Iic 0)) ∅ :=
  ⟨profilePair blockProfile, profileTime, profileBase blockProfile,
    profilePair (selfSimilarProfile 1), profilePair (selfSimilarProfile 2),
    isTangentFlowAt_iff.mpr (isTangentFlowAlong_block_one.isTangentFlowAt
      (tendsto_powTwoScale tendsto_evenBlockExp)),
    isTangentFlowAt_iff.mpr (isTangentFlowAlong_block_two.isTangentFlowAt
      (tendsto_powTwoScale tendsto_oddBlockExp)),
    fun _ hT => fDistance_selfSimilar_pos hT,
    fun c _ _ hT => fDistance_shiftRescale_selfSimilar_pos c hT⟩

end Bamler.MetricFlowPair

namespace Bamler.MetricFlow

open MetricFlowPair

/-- **Journal Remark 6.23: tangent flows need not be unique** (Inventiones p. 1223). There are a
metric flow over `(-∞, 0]`, a point `x₀` at time `0`, and two pairs `Q₁, Q₂ ∈ 𝔽^*_{(-∞,0]}` that
are tangent flows at `x₀` (journal Definition 6.22, along scales `λ_k → ∞`) but are at positive
intrinsic distance on every window `[-T, 0]`, so are not almost-always isometric there, even
after any parabolic rescaling of `Q₁`: the tangent flow depends on the sequence of scales.
Explicitly, for the block flow `profileFlow blockProfile`, `Q₁ = profilePair (√(-t))` along
`2^{k(2k+1)}` and `Q₂ = profilePair (2√(-t))` along `2^{(2k+1)(k+1)}`
(`isTangentFlowAlong_block_one`, `isTangentFlowAlong_block_two`). -/
theorem exists_isTangentFlowAt_ne :
    ∃ (F : MetricFlow.{0} (Iic (0 : ℝ))) (x₀ : F.Slice ⟨0, self_mem_Iic⟩)
      (Q₁ Q₂ : MetricFlowPair.{0} (Iic (0 : ℝ))),
      F.IsTangentFlowAt ⟨0, self_mem_Iic⟩ x₀ Q₁ ∧ F.IsTangentFlowAt ⟨0, self_mem_Iic⟩ x₀ Q₂ ∧
      (∀ T : ℝ, 0 < T → 0 < fDistance (Q₁.restrict (Icc_subset_Iic_self : Icc (-T) 0 ⊆ Iic 0))
        (Q₂.restrict (Icc_subset_Iic_self : Icc (-T) 0 ⊆ Iic 0)) ∅) ∧
      ∀ (c : ℝ≥0) [NeZero c] (T : ℝ), 0 < T → 0 < fDistance ((Q₁.shiftRescale 0 c).restrict
          ((Icc_subset_Iic_self : Icc (-T) 0 ⊆ Iic 0).trans (Iic_zero_subset_parabolicTimes c)))
        (Q₂.restrict (Icc_subset_Iic_self : Icc (-T) 0 ⊆ Iic 0)) ∅ :=
  ⟨profileFlow blockProfile, profileBase blockProfile,
    profilePair (selfSimilarProfile 1), profilePair (selfSimilarProfile 2),
    isTangentFlowAlong_block_one.isTangentFlowAt (tendsto_powTwoScale tendsto_evenBlockExp),
    isTangentFlowAlong_block_two.isTangentFlowAt (tendsto_powTwoScale tendsto_oddBlockExp),
    fun _ hT => fDistance_selfSimilar_pos hT,
    fun c _ _ hT => fDistance_shiftRescale_selfSimilar_pos c hT⟩

/-- **Journal Remark 6.23, discretely self-similar example.** The profile flow of
`a(s) = κ(s) √(-s)`, with `κ(s) ∈ {1, 2}` periodic in `log₁₆ (-s)`, has the two tangent flows
`profilePair a` along `4^k` and `profilePair (t ↦ 2 a(t / 4))` along `2 · 4^k`, with exact
convergence, and they are at positive intrinsic distance on every window `[-T, 0]`. -/
theorem exists_isTangentFlowAlong_ne_of_discretelySelfSimilar :
    ∃ (F : MetricFlow.{0} (Iic (0 : ℝ))) (x₀ : F.Slice ⟨0, self_mem_Iic⟩)
      (Q₁ Q₂ : MetricFlowPair.{0} (Iic (0 : ℝ))) (scale₁ scale₂ : ℕ → ℝ≥0)
      (h₁ : ∀ k, NeZero (scale₁ k))
      (h₂ : ∀ k, NeZero (scale₂ k)),
      Tendsto (fun k => (scale₁ k : ℝ)) atTop atTop ∧
      Tendsto (fun k => (scale₂ k : ℝ)) atTop atTop ∧
      @IsTangentFlowAlong _ F ⟨0, self_mem_Iic⟩ x₀ Q₁ scale₁ h₁ ∧
      @IsTangentFlowAlong _ F ⟨0, self_mem_Iic⟩ x₀ Q₂ scale₂ h₂ ∧
      ∀ T : ℝ, 0 < T → 0 < fDistance (Q₁.restrict (Icc_subset_Iic_self : Icc (-T) 0 ⊆ Iic 0))
        (Q₂.restrict (Icc_subset_Iic_self : Icc (-T) 0 ⊆ Iic 0)) ∅ :=
  ⟨profileFlow oscillatingProfile, profileBase oscillatingProfile,
    profilePair oscillatingProfile, profilePair (rescaledProfile 2 oscillatingProfile),
    fourPowScale, twoFourPowScale, inferInstance, inferInstance, tendsto_fourPowScale,
    tendsto_twoFourPowScale, isTangentFlowAlong_oscillating_four,
    isTangentFlowAlong_oscillating_two, fun _ hT => fDistance_oscillating_pos hT⟩

end Bamler.MetricFlow
