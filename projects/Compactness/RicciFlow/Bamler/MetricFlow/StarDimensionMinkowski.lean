/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.StarDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! # Star-Minkowski dimension of metric flows and `dim_H* ≤ dim_M*`

Bamler journal Definition 3.31 (arXiv source: the unlabeled definition after
Definition 3.30) and the inequality `dim_H* S ≤ dim_M* S` stated after it.

The covering number counts defined P-star balls `P*(xᵢ;r)`, `i = 1, …, N`; the printed
union `⋃_{i=1}^∞` is read as `⋃_{i=1}^N`. The localizing neighbourhood printed
`P*(x₀;A,T⁻,T⁺)` is read as `P*(x₀;A,-T⁻,T⁺)`, following journal Definition 3.27.
The ratio `log N / log (1/r)` is valued in `[0, ∞]`, with value `∞` when no finite cover
exists, and the upper limit is taken as `r → 0⁺`.

The inequality is proved under the hypothesis `IsStarSigmaBounded`: `S` is covered by
countably many defined neighbourhoods. This holds for a set in one neighbourhood, for a whole
time slice, and for every set meeting only countably many time slices. The source's "as usual"
argument uses it.

The exact range of the inequality is settled in `StarDimensionGeneral`. It holds exactly for
sigma-bounded sets and for sets with `dim_M* = ∞`, and every set of an `H`-concentrated flow is
sigma-bounded. For general metric flows the hypothesis cannot be dropped: `W₁` distances between
conjugate heat kernels from different times may be infinite, and `StarDimensionCounterexample`
builds a flow over `(-∞, 0)` with a set that is not sigma-bounded and violates the inequality.
-/
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ} (F : MetricFlow.{u} I)

/-- The source covering number `N_covering(S, r)`: the least number of defined radius-`r`
P-star balls covering `S`, and `⊤` when no finite cover exists. -/
noncomputable def starCoveringNumber (S : Set F.SpaceTime) (r : ℝ≥0) : ℕ∞ :=
  ⨅ (C : Finset F.SpaceTime) (_ : ∀ x ∈ C, (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I)
    (_ : S ⊆ ⋃ x ∈ C, F.starBall x r), (C.card : ℕ∞)

/-- The source ratio `log N_covering(S, r) / log (1 / r)`, and `∞` without a finite cover.
Mathlib's convention `Real.log 0 = 0` gives the empty set ratio `0`. -/
noncomputable def starMinkowskiRatio (S : Set F.SpaceTime) (r : ℝ≥0) : ℝ≥0∞ :=
  if F.starCoveringNumber S r = ⊤ then ∞ else
    ENNReal.ofReal (Real.log ((F.starCoveringNumber S r).toNat : ℝ) / Real.log (1 / (r : ℝ)))

/-- Bamler's star-Minkowski dimension: the supremum over defined neighbourhoods
`P*(x₀;A,-T⁻,T⁺)` of the upper limit as `r → 0⁺` of the localized ratio. -/
noncomputable def starMinkowskiDim (S : Set F.SpaceTime) : ℝ≥0∞ :=
  ⨆ (x₀ : F.SpaceTime) (A : ℝ≥0) (Tm : ℝ≥0) (Tp : ℝ≥0) (hb : (x₀.time : ℝ) - Tm ∈ I),
    limsup (fun r : ℝ≥0 =>
      F.starMinkowskiRatio (S ∩ F.parabolicNeighborhood x₀ A Tm Tp hb) r) (𝓝[>] 0)

/-- A set contained in one defined P-star parabolic neighbourhood. -/
def IsStarBounded (S : Set F.SpaceTime) : Prop :=
  ∃ (x₀ : F.SpaceTime) (A Tm Tp : ℝ≥0) (hb : (x₀.time : ℝ) - Tm ∈ I),
    S ⊆ F.parabolicNeighborhood x₀ A Tm Tp hb

/-- A set covered by countably many defined P-star parabolic neighbourhoods. -/
def IsStarSigmaBounded (S : Set F.SpaceTime) : Prop :=
  ∃ Q : Set (Set F.SpaceTime), Q.Countable ∧ (∀ P ∈ Q, F.IsStarBounded P) ∧ S ⊆ ⋃₀ Q

variable {F}

/-! ### Covering numbers and ratios -/

/-- Any finite cover by defined balls bounds the covering number. -/
theorem starCoveringNumber_le_card {S : Set F.SpaceTime} {r : ℝ≥0} (C : Finset F.SpaceTime)
    (hC : ∀ x ∈ C, (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I) (hS : S ⊆ ⋃ x ∈ C, F.starBall x r) :
    F.starCoveringNumber S r ≤ C.card :=
  iInf₂_le_of_le C hC (iInf_le _ hS)

/-- A finite covering number is attained by a cover. -/
theorem exists_card_eq_starCoveringNumber {S : Set F.SpaceTime} {r : ℝ≥0}
    (h : F.starCoveringNumber S r ≠ ⊤) :
    ∃ C : Finset F.SpaceTime, (∀ x ∈ C, (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I) ∧
      S ⊆ ⋃ x ∈ C, F.starBall x r ∧ C.card = (F.starCoveringNumber S r).toNat := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
  have hlt : F.starCoveringNumber S r < ((n + 1 : ℕ) : ℕ∞) := by
    rw [← hn]
    exact_mod_cast Nat.lt_succ_self n
  obtain ⟨C, hC⟩ := iInf_lt_iff.1 hlt
  obtain ⟨hCdef, hC⟩ := iInf_lt_iff.1 hC
  obtain ⟨hCcov, hC⟩ := iInf_lt_iff.1 hC
  have hle : n ≤ C.card := by
    have := starCoveringNumber_le_card C hCdef hCcov
    rw [← hn] at this
    exact_mod_cast this
  refine ⟨C, hCdef, hCcov, ?_⟩
  rw [← hn, ENat.toNat_natCast]
  have : C.card < n + 1 := by exact_mod_cast hC
  omega

/-- Covering numbers are monotone in the set. -/
theorem starCoveringNumber_mono {S T : Set F.SpaceTime} (hST : S ⊆ T) (r : ℝ≥0) :
    F.starCoveringNumber S r ≤ F.starCoveringNumber T r :=
  le_iInf₂ fun C hC => le_iInf fun hT => starCoveringNumber_le_card C hC (hST.trans hT)

/-- The empty set has covering number zero. -/
theorem starCoveringNumber_empty (r : ℝ≥0) : F.starCoveringNumber ∅ r = 0 :=
  nonpos_iff_eq_zero.1 ((starCoveringNumber_le_card (F := F) ∅ (by simp)
    (empty_subset _)).trans_eq (by simp))

/-- A finite cover of radius `r ≤ δ` bounds the scale-`δ` content by `N r ^ d`. -/
theorem starHausdorffContent_le_starCoveringNumber_mul {S : Set F.SpaceTime} {d δ r : ℝ≥0}
    (hr : 0 < r) (hrδ : r ≤ δ) (hN : F.starCoveringNumber S r ≠ ⊤) :
    F.starHausdorffContent d δ S ≤
      ((F.starCoveringNumber S r).toNat : ℝ≥0∞) * (r : ℝ≥0∞) ^ (d : ℝ) := by
  obtain ⟨C, hCdef, hCcov, hCcard⟩ := exists_card_eq_starCoveringNumber hN
  have hinj : Function.Injective fun x : F.SpaceTime => (x, r) := fun _ _ h =>
    (Prod.mk.inj h).1
  set D : Finset (F.SpaceTime × ℝ≥0) := C.map ⟨fun x => (x, r), hinj⟩ with hD
  have hadm : ∀ p ∈ D, F.IsStarCoverBall δ p := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hp
    exact ⟨hr, hrδ, hCdef x hx⟩
  have hcov : S ⊆ ⋃ p ∈ D, F.starBall p.1 p.2 := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hCcov hy)
    exact mem_iUnion₂.2 ⟨(x, r), Finset.mem_map_of_mem _ hx, hyx⟩
  calc
    _ ≤ ∑ p ∈ D, (p.2 : ℝ≥0∞) ^ (d : ℝ) := starHausdorffContent_le_sum D hadm hcov
    _ = _ := by
      simp only [hD, Finset.sum_map, Function.Embedding.coeFn_mk, Finset.sum_const,
        nsmul_eq_mul, hCcard]

/-- Ratios are monotone in the set at radii below one. -/
theorem starMinkowskiRatio_mono {S T : Set F.SpaceTime} (hST : S ⊆ T) {r : ℝ≥0}
    (hr0 : 0 < r) (hr1 : r < 1) :
    F.starMinkowskiRatio S r ≤ F.starMinkowskiRatio T r := by
  by_cases hT : F.starCoveringNumber T r = ⊤
  · simp [starMinkowskiRatio, hT]
  have hle := starCoveringNumber_mono hST r
  have hS : F.starCoveringNumber S r ≠ ⊤ := ne_top_of_le_ne_top hT hle
  have hL : 0 < Real.log (1 / (r : ℝ)) := by
    apply Real.log_pos
    rw [one_div]
    exact one_lt_inv_iff₀.2 ⟨by exact_mod_cast hr0, by exact_mod_cast hr1⟩
  simp only [starMinkowskiRatio, hS, hT, ite_false]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ hL.le
  have hnat := ENat.toNat_le_toNat hle hT
  rcases Nat.eq_zero_or_pos (F.starCoveringNumber S r).toNat with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hnat)

/-- The empty set has ratio zero. -/
theorem starMinkowskiRatio_empty (r : ℝ≥0) : F.starMinkowskiRatio ∅ r = 0 := by
  simp [starMinkowskiRatio, starCoveringNumber_empty]

/-- A ratio below `s` at a radius in `(0,1)` gives the covering bound `N r ^ s ≤ 1`. -/
theorem starCoveringNumber_mul_rpow_le_one {S : Set F.SpaceTime} {r s : ℝ≥0}
    (hr0 : 0 < r) (hr1 : r < 1) (h : F.starMinkowskiRatio S r < s) :
    F.starCoveringNumber S r ≠ ⊤ ∧
      ((F.starCoveringNumber S r).toNat : ℝ≥0∞) * (r : ℝ≥0∞) ^ (s : ℝ) ≤ 1 := by
  have hN : F.starCoveringNumber S r ≠ ⊤ := by
    intro hN
    simp [starMinkowskiRatio, hN] at h
  refine ⟨hN, ?_⟩
  set n := (F.starCoveringNumber S r).toNat with hn
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · simp [h0]
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hL : 0 < Real.log (1 / (r : ℝ)) := by
    apply Real.log_pos
    rw [one_div]
    exact one_lt_inv_iff₀.2 ⟨hr0', by exact_mod_cast hr1⟩
  have hratio : Real.log n / Real.log (1 / (r : ℝ)) < s := by
    simp only [starMinkowskiRatio, hN, ite_false] at h
    rw [← hn] at h
    have hnonneg : 0 ≤ Real.log n / Real.log (1 / (r : ℝ)) :=
      div_nonneg (Real.log_natCast_nonneg n) hL.le
    simpa using (ENNReal.ofReal_lt_iff_lt_toReal hnonneg ENNReal.coe_ne_top).1 h
  have hlog : Real.log n < (s : ℝ) * Real.log (1 / (r : ℝ)) := (div_lt_iff₀ hL).1 hratio
  have hreal : (n : ℝ) * (r : ℝ) ^ (s : ℝ) < 1 := by
    have hpos' : (0 : ℝ) < n := by exact_mod_cast hpos
    have hprod : 0 < (n : ℝ) * (r : ℝ) ^ (s : ℝ) := mul_pos hpos' (Real.rpow_pos_of_pos hr0' _)
    rw [← Real.log_neg_iff hprod, Real.log_mul hpos'.ne' (Real.rpow_pos_of_pos hr0' _).ne',
      Real.log_rpow hr0']
    rw [one_div, Real.log_inv] at hlog
    linarith
  have hcast : ((n : ℝ≥0∞) * (r : ℝ≥0∞) ^ (s : ℝ)) =
      (((n : ℝ≥0) * r ^ (s : ℝ) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ s.coe_nonneg]
    rfl
  rw [hcast, ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe]
  push_cast
  exact hreal.le

/-! ### Minkowski dimension -/

/-- Monotonicity of the star-Minkowski dimension. -/
theorem starMinkowskiDim_mono {S T : Set F.SpaceTime} (hST : S ⊆ T) :
    F.starMinkowskiDim S ≤ F.starMinkowskiDim T := by
  unfold starMinkowskiDim
  refine iSup_mono fun x₀ => iSup_mono fun A => iSup_mono fun Tm => iSup_mono fun Tp =>
    iSup_mono fun hb => limsup_le_limsup ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ≥0) < 1 from one_pos)] with r hr
  exact starMinkowskiRatio_mono (inter_subset_inter_left _ hST) hr.1 hr.2

/-- The empty set has star-Minkowski dimension zero. -/
theorem starMinkowskiDim_empty : F.starMinkowskiDim (∅ : Set F.SpaceTime) = 0 := by
  simp [starMinkowskiDim, starMinkowskiRatio_empty]

/-- A set inside one neighbourhood has its own ratio's upper limit below `dim_M*`. -/
theorem limsup_starMinkowskiRatio_le_starMinkowskiDim {S : Set F.SpaceTime}
    {x₀ : F.SpaceTime} {A Tm Tp : ℝ≥0} {hb : (x₀.time : ℝ) - Tm ∈ I}
    (hS : S ⊆ F.parabolicNeighborhood x₀ A Tm Tp hb) :
    limsup (fun r : ℝ≥0 => F.starMinkowskiRatio S r) (𝓝[>] 0) ≤ F.starMinkowskiDim S := by
  have heq : S ∩ F.parabolicNeighborhood x₀ A Tm Tp hb = S := inter_eq_left.2 hS
  unfold starMinkowskiDim
  refine le_iSup_of_le x₀ <| le_iSup_of_le A <| le_iSup_of_le Tm <| le_iSup_of_le Tp <|
    le_iSup_of_le hb ?_
  rw [heq]

/-! ### The comparison `dim_H* ≤ dim_M*` -/

/-- If the upper limit of the ratio is below `s`, every exponent above `s` has zero measure. -/
theorem starHausdorffMeasure_eq_zero_of_limsup_lt {S : Set F.SpaceTime} {s s' : ℝ≥0}
    (hS : limsup (fun r : ℝ≥0 => F.starMinkowskiRatio S r) (𝓝[>] 0) < s) (hss' : s < s') :
    F.starHausdorffMeasure s' S = 0 := by
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ≥0), F.starMinkowskiRatio S r < s :=
    eventually_lt_of_limsup_lt hS
  have hexp : (0 : ℝ) < (s' : ℝ) - s := sub_pos.2 (by exact_mod_cast hss')
  rw [starHausdorffMeasure_apply]
  refine le_antisymm (iSup₂_le fun δ hδ => ?_) bot_le
  refine ge_of_tendsto (tendsto_coe_rpow_nhdsGT_zero hexp) ?_
  filter_upwards [hev, Ioo_mem_nhdsGT (lt_min hδ one_pos)] with r hr hr'
  have hrδ : r ≤ δ := hr'.2.le.trans (min_le_left _ _)
  have hr1 : r < 1 := hr'.2.trans_le (min_le_right _ _)
  obtain ⟨hN, hbound⟩ := starCoveringNumber_mul_rpow_le_one hr'.1 hr1 hr
  have hr0 : (r : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hr'.1.ne'
  calc
    F.starHausdorffContent s' δ S ≤
        ((F.starCoveringNumber S r).toNat : ℝ≥0∞) * (r : ℝ≥0∞) ^ (s' : ℝ) :=
      starHausdorffContent_le_starCoveringNumber_mul hr'.1 hrδ hN
    _ = ((F.starCoveringNumber S r).toNat : ℝ≥0∞) * (r : ℝ≥0∞) ^ (s : ℝ) *
        (r : ℝ≥0∞) ^ ((s' : ℝ) - s) := by
      rw [mul_assoc, ← ENNReal.rpow_add _ _ hr0 ENNReal.coe_ne_top, add_sub_cancel]
    _ ≤ 1 * (r : ℝ≥0∞) ^ ((s' : ℝ) - s) := mul_le_mul' hbound le_rfl
    _ = (r : ℝ≥0∞) ^ ((s' : ℝ) - s) := one_mul _

/-- For a bounded set, exponents above its star-Minkowski dimension have zero measure. -/
theorem starHausdorffMeasure_eq_zero_of_starMinkowskiDim_lt {S : Set F.SpaceTime}
    (hS : F.IsStarBounded S) {s s' : ℝ≥0} (hs : F.starMinkowskiDim S < s) (hss' : s < s') :
    F.starHausdorffMeasure s' S = 0 := by
  obtain ⟨x₀, A, Tm, Tp, hb, hsub⟩ := hS
  exact starHausdorffMeasure_eq_zero_of_limsup_lt
    ((limsup_starMinkowskiRatio_le_starMinkowskiDim hsub).trans_lt hs) hss'

/-- Bamler's inequality `dim_H* S ≤ dim_M* S` for countable unions of bounded sets. -/
theorem starHausdorffDim_le_starMinkowskiDim {S : Set F.SpaceTime}
    (hS : F.IsStarSigmaBounded S) : F.starHausdorffDim S ≤ F.starMinkowskiDim S := by
  obtain ⟨Q, hQ, hbdd, hcov⟩ := hS
  by_contra hlt
  obtain ⟨s', hs'₁, hs'₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (not_le.1 hlt)
  obtain ⟨s, hs₁, hs₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs'₁
  have hsub : S ⊆ ⋃ P ∈ Q, S ∩ P := by
    intro y hy
    obtain ⟨P, hP, hyP⟩ := mem_sUnion.1 (hcov hy)
    exact mem_iUnion₂.2 ⟨P, hP, hy, hyP⟩
  have hzero : F.starHausdorffMeasure s' S = 0 := by
    refine measure_mono_null hsub ((measure_biUnion_null_iff hQ).2 fun P hP => ?_)
    obtain ⟨x₀, A, Tm, Tp, hb, hP'⟩ := hbdd P hP
    exact starHausdorffMeasure_eq_zero_of_starMinkowskiDim_lt
      ⟨x₀, A, Tm, Tp, hb, inter_subset_right.trans hP'⟩
      ((starMinkowskiDim_mono inter_subset_left).trans_lt hs₁) (by exact_mod_cast hs₂)
  exact (starHausdorffDim_le_of_lt_top (hzero.trans_lt ENNReal.zero_lt_top)).not_gt hs'₂

/-! ### Bounded and sigma-bounded sets -/

/-- Subsets of bounded sets are bounded. -/
theorem IsStarBounded.mono {S T : Set F.SpaceTime} (hT : F.IsStarBounded T) (hST : S ⊆ T) :
    F.IsStarBounded S := by
  obtain ⟨x₀, A, Tm, Tp, hb, h⟩ := hT
  exact ⟨x₀, A, Tm, Tp, hb, hST.trans h⟩

/-- A bounded set is sigma-bounded. -/
theorem IsStarBounded.isStarSigmaBounded {S : Set F.SpaceTime} (hS : F.IsStarBounded S) :
    F.IsStarSigmaBounded S :=
  ⟨{S}, countable_singleton S, by simpa using hS, by simp⟩

/-- A point lies in its own zero-time neighbourhood of unit spatial radius. -/
theorem isStarBounded_singleton (x : F.SpaceTime) : F.IsStarBounded {x} :=
  ⟨x, 1, 0, 0, by simp, singleton_subset_iff.2
    (F.mem_parabolicNeighborhood_self x 1 0 0 one_pos (by simp))⟩

/-- Countable sets are sigma-bounded. -/
theorem isStarSigmaBounded_of_countable {S : Set F.SpaceTime} (hS : S.Countable) :
    F.IsStarSigmaBounded S := by
  refine ⟨(fun x => ({x} : Set F.SpaceTime)) '' S, hS.image _, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact isStarBounded_singleton x
  · intro x hx
    exact mem_sUnion.2 ⟨{x}, mem_image_of_mem _ hx, mem_singleton x⟩

/-- Subsets of sigma-bounded sets are sigma-bounded. -/
theorem IsStarSigmaBounded.mono {S T : Set F.SpaceTime} (hT : F.IsStarSigmaBounded T)
    (hST : S ⊆ T) : F.IsStarSigmaBounded S := by
  obtain ⟨Q, hQ, hb, hcov⟩ := hT
  exact ⟨Q, hQ, hb, hST.trans hcov⟩

/-- Countable unions of sigma-bounded sets are sigma-bounded. -/
theorem isStarSigmaBounded_biUnion {ι : Type*} {s : Set ι} (hs : s.Countable)
    {S : ι → Set F.SpaceTime} (h : ∀ i ∈ s, F.IsStarSigmaBounded (S i)) :
    F.IsStarSigmaBounded (⋃ i ∈ s, S i) := by
  choose! Q hQ hb hcov using h
  refine ⟨⋃ i ∈ s, Q i, hs.biUnion hQ, ?_, ?_⟩
  · intro P hP
    obtain ⟨i, hi, hPi⟩ := mem_iUnion₂.1 hP
    exact hb i hi P hPi
  · exact iUnion₂_subset fun i hi =>
      (hcov i hi).trans (sUnion_mono (subset_biUnion_of_mem (u := Q) hi))

/-- A whole time slice is sigma-bounded: unit balls about a countable dense set cover it. -/
theorem isStarSigmaBounded_slice (t : I) :
    F.IsStarSigmaBounded {y : F.SpaceTime | y.time = t} := by
  obtain ⟨D, hD, hdense⟩ := TopologicalSpace.exists_countable_dense (F.Slice t)
  refine ⟨(fun x => F.parabolicNeighborhood ⟨t, x⟩ 1 0 0 (by simp)) '' D, hD.image _, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact ⟨⟨t, x⟩, 1, 0, 0, by simp, subset_rfl⟩
  · rintro ⟨s, y⟩ hy
    change s = t at hy
    subst hy
    obtain ⟨x, hxD, hxy⟩ := hdense.exists_dist_lt y one_pos
    refine mem_sUnion.2 ⟨_, mem_image_of_mem _ hxD, ?_⟩
    exact (mem_parabolicNeighborhood_zero_time_iff F s x y 1).2 (by simpa [dist_comm] using hxy)

/-- A set meeting only countably many time slices is sigma-bounded. -/
theorem isStarSigmaBounded_of_countable_time_image {S : Set F.SpaceTime}
    (hS : ((fun y : F.SpaceTime => y.time) '' S).Countable) : F.IsStarSigmaBounded S := by
  refine (isStarSigmaBounded_biUnion hS fun t _ => isStarSigmaBounded_slice t).mono ?_
  intro y hy
  exact mem_iUnion₂.2 ⟨y.time, mem_image_of_mem _ hy, rfl⟩

/-- Bamler's inequality for a set inside one defined neighbourhood. -/
theorem starHausdorffDim_le_starMinkowskiDim_of_isStarBounded {S : Set F.SpaceTime}
    (hS : F.IsStarBounded S) : F.starHausdorffDim S ≤ F.starMinkowskiDim S :=
  starHausdorffDim_le_starMinkowskiDim hS.isStarSigmaBounded

end Bamler.MetricFlow
