/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PointedPastPair
import RicciFlow.Bamler.MetricFlow.PairRescalingDistance
import RicciFlow.Bamler.MetricFlow.PairSingletonSlice
/-! # Tangent flows
Journal Definition 6.22. For a point `x₀ ∈ 𝒳_{t₀}` of a metric flow, the rescalings
`(𝒳^{-t₀,λ}, ν^{-t₀,λ}_{x₀})` of the pair of the past of `x₀` are compared, on the part of their
domain in `[-T, 0]`, with a pair `(𝒳^∞, ν^∞) ∈ 𝔽^*_{(-∞,0]}`. The latter is a tangent flow at
`x₀` if, along scales `λ_k → ∞`, the intrinsic distances on these windows tend to zero for every
`T > 0`, and a tangent flow at infinity if `λ_k → 0`.

The pair of the past of `x₀` is `MetricFlow.pointedPastPair`: the intrinsic support flow with
the conjugate heat kernel of `x₀`, defined at every time before `t₀`. The journal's restriction
`𝒳^{-t₀,λ_k}_{[-T,0]}` is the restriction to the rescaled closed past inside `[-T, 0]`; both
pairs are compared on that common window, which is all of `[-T, 0]` for large `k` when the time
domain contains an interval `(t₀ - δ, t₀]`.

The general form is `MetricFlowPair.IsPastTangentAlong`, for any pair `R` over an ambient time set
`K` based at a time `t₀`, compared on the window `c² (K - t₀) ∩ [-T, 0]` with vanishing density of
the rescaled missing AMBIENT times. The flow definition is its instance for the pointed past pair
(`MetricFlow.isTangentFlowAlong_iff_isPastTangentAlong`). For a point of a metric flow PAIR over
`I`, whose actual times are only conull in `I` and may contain no interval, Definition 6.22 is
`MetricFlowPair.IsTangentFlowAlong`: the instance for the pair of the past
`MetricFlowPair.pointedPast` over the closed past of the AMBIENT time set `I`. When `I` is an
interval, the density condition forces the ambient windows `[t₀ - T/λ_k², t₀]` to lie eventually
in `I` (`MetricFlowPair.IsTangentFlowAlong.eventually_Icc_subset`).
-/
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
universe u
noncomputable section
namespace Bamler.MetricFlow
variable {I : Set ℝ} (F : MetricFlow.{u} I)

/-- The rescaled pair of the past of `x₀ ∈ 𝒳_{t₀}`: the journal pair
`(𝒳^{-t₀,λ}, ν^{-t₀,λ}_{x₀})` with `λ = c`, over the rescaled closed past. -/
abbrev rescaledPointedPair (t₀ : I) (x₀ : F.Slice t₀) (c : ℝ≥0) [NeZero c] :
    MetricFlowPair.{u} (parabolicTimes (I ∩ Iic (t₀ : ℝ)) c (-((c : ℝ) ^ 2 * t₀))) :=
  (F.pointedPastPair t₀ x₀).shiftRescale t₀ c

/-- The comparison window at scale `c` and depth `T`: the rescaled closed past of `t₀` inside
`[-T, 0]`. -/
def tangentWindow (I : Set ℝ) (t₀ : ℝ) (c : ℝ≥0) (T : ℝ) : Set ℝ :=
  parabolicTimes (I ∩ Iic t₀) c (-((c : ℝ) ^ 2 * t₀)) ∩ Icc (-T) 0

theorem tangentWindow_subset_domain (I : Set ℝ) (t₀ : ℝ) (c : ℝ≥0) (T : ℝ) :
    tangentWindow I t₀ c T ⊆ parabolicTimes (I ∩ Iic t₀) c (-((c : ℝ) ^ 2 * t₀)) :=
  inter_subset_left

theorem tangentWindow_subset_Iic (I : Set ℝ) (t₀ : ℝ) (c : ℝ≥0) (T : ℝ) :
    tangentWindow I t₀ c T ⊆ Iic 0 :=
  fun _ ht => ht.2.2

/-- The window is all of `[-T, 0]` once the time domain contains `[t₀ - T / c², t₀]`. -/
theorem tangentWindow_eq_Icc {I : Set ℝ} {t₀ : ℝ} {c : ℝ≥0} [NeZero c] {T : ℝ}
    (hW : Icc (t₀ - T / (c : ℝ) ^ 2) t₀ ⊆ I) : tangentWindow I t₀ c T = Icc (-T) 0 := by
  refine inter_eq_right.mpr ?_
  rw [← shiftTimes_Icc (c := c) (T := t₀) T]
  exact parabolicTimes_mono fun t ht => ⟨hW ht, ht.2⟩

/-- If the comparison windows are eventually all of `[-T, 0]`, the rescaled missing times have
vanishing local density at depth `T`. -/
theorem tendsto_volume_diff_tangentWindow {I : Set ℝ} {t₀ : ℝ} {scale : ℕ → ℝ≥0}
    [∀ k, NeZero (scale k)] {T : ℝ}
    (hW : ∀ᶠ k in atTop, Icc (t₀ - T / (scale k : ℝ) ^ 2) t₀ ⊆ I) :
    Tendsto (fun k => volume (Icc (-T) 0 \ tangentWindow I t₀ (scale k) T)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hW] with k hk
  rw [tangentWindow_eq_Icc hk, sdiff_self, measure_empty]

/-- The intrinsic distance at scale `c` and depth `T` between the rescaled pair of the past of
`x₀` and a pair over `(-∞, 0]`, on their common window. -/
def tangentDistance (t₀ : I) (x₀ : F.Slice t₀) (Q : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (c : ℝ≥0) [NeZero c] (T : ℝ) : ℝ≥0∞ :=
  MetricFlowPair.fDistance
    ((F.rescaledPointedPair t₀ x₀ c).restrict (tangentWindow_subset_domain I t₀ c T))
    (Q.restrict (tangentWindow_subset_Iic I t₀ c T)) ∅

/-- Journal Definition 6.22 along a given sequence of nonzero scales: `Q ∈ 𝔽^*_{(-∞,0]}`; for
every `T > 0` the rescalings of the pair of the past of `x₀` by the scales converge to `Q` on
the common window in `[-T, 0]`; and, as journal Remark 6.23 requires (Inventiones p. 1223), the
rescaled missing times have vanishing local density: the volume of the part of `[-T, 0]` outside
the rescaled closed past tends to zero. Without the last condition the definition would be
vacuous at a point with no past (every pair would be a tangent flow there). -/
def IsTangentFlowAlong (t₀ : I) (x₀ : F.Slice t₀) (Q : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (scale : ℕ → ℝ≥0) [∀ k, NeZero (scale k)] : Prop :=
  Q.HasSingletonSlice 0 ∧
    (∀ T : ℝ, 0 < T → Tendsto (fun k => F.tangentDistance t₀ x₀ Q (scale k) T) atTop (𝓝 0)) ∧
    ∀ T : ℝ, 0 < T →
      Tendsto (fun k => volume (Icc (-T) 0 \ tangentWindow I t₀ (scale k) T)) atTop (𝓝 0)

/-- Journal Definition 6.22: `Q` is a tangent flow of the flow at `x₀ ∈ 𝒳_{t₀}`. -/
def IsTangentFlowAt (t₀ : I) (x₀ : F.Slice t₀) (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) : Prop :=
  ∃ (scale : ℕ → ℝ≥0) (h : ∀ k, NeZero (scale k)),
    Tendsto (fun k => (scale k : ℝ)) atTop atTop ∧ @IsTangentFlowAlong I F t₀ x₀ Q scale h

/-- Journal Definition 6.22: `Q` is a tangent flow of the flow at infinity, based at
`x₀ ∈ 𝒳_{t₀}`. -/
def IsTangentFlowAtInfinity (t₀ : I) (x₀ : F.Slice t₀)
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) : Prop :=
  ∃ (scale : ℕ → ℝ≥0) (h : ∀ k, NeZero (scale k)),
    Tendsto (fun k => (scale k : ℝ)) atTop (𝓝 0) ∧ @IsTangentFlowAlong I F t₀ x₀ Q scale h

variable {F}

/-- Tangent convergence along scales passes to every subsequence of the scales. -/
theorem IsTangentFlowAlong.comp_strictMono {t₀ : I} {x₀ : F.Slice t₀}
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} {scale : ℕ → ℝ≥0} [hs : ∀ k, NeZero (scale k)]
    (h : F.IsTangentFlowAlong t₀ x₀ Q scale) {g : ℕ → ℕ} (hg : StrictMono g) :
    @IsTangentFlowAlong I F t₀ x₀ Q (scale ∘ g) (fun k => hs (g k)) :=
  ⟨h.1, fun T hT => (h.2.1 T hT).comp hg.tendsto_atTop,
    fun T hT => (h.2.2 T hT).comp hg.tendsto_atTop⟩

/-- A tangent flow along scales tending to infinity is a tangent flow. -/
theorem IsTangentFlowAlong.isTangentFlowAt {t₀ : I} {x₀ : F.Slice t₀}
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} {scale : ℕ → ℝ≥0} [hs : ∀ k, NeZero (scale k)]
    (h : F.IsTangentFlowAlong t₀ x₀ Q scale)
    (hscale : Tendsto (fun k => (scale k : ℝ)) atTop atTop) : F.IsTangentFlowAt t₀ x₀ Q :=
  ⟨scale, hs, hscale, h⟩

/-- A tangent flow along scales tending to zero is a tangent flow at infinity. -/
theorem IsTangentFlowAlong.isTangentFlowAtInfinity {t₀ : I} {x₀ : F.Slice t₀}
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} {scale : ℕ → ℝ≥0} [hs : ∀ k, NeZero (scale k)]
    (h : F.IsTangentFlowAlong t₀ x₀ Q scale)
    (hscale : Tendsto (fun k => (scale k : ℝ)) atTop (𝓝 0)) :
    F.IsTangentFlowAtInfinity t₀ x₀ Q :=
  ⟨scale, hs, hscale, h⟩

/-- Every tangent flow lies in `𝔽^*_{(-∞,0]}`: its terminal slice is a single point. -/
theorem IsTangentFlowAt.hasSingletonSlice {t₀ : I} {x₀ : F.Slice t₀}
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (h : F.IsTangentFlowAt t₀ x₀ Q) :
    Q.HasSingletonSlice 0 := by
  obtain ⟨_, _, _, h⟩ := h
  exact h.1

end Bamler.MetricFlow

namespace Bamler.MetricFlowPair
open MetricFlow

section PastPair

variable {K : Set ℝ}

/-- The comparison window at scale `c` and depth `T` of a pair over an ambient time set `K`,
based at the time `t₀`: the rescaled ambient time set `c² (K - t₀)` inside `[-T, 0]`. -/
def pastWindow (K : Set ℝ) (t₀ : ℝ) (c : ℝ≥0) (T : ℝ) : Set ℝ :=
  parabolicTimes K c (-((c : ℝ) ^ 2 * t₀)) ∩ Icc (-T) 0

theorem pastWindow_subset_domain (K : Set ℝ) (t₀ : ℝ) (c : ℝ≥0) (T : ℝ) :
    pastWindow K t₀ c T ⊆ parabolicTimes K c (-((c : ℝ) ^ 2 * t₀)) :=
  inter_subset_left

theorem pastWindow_subset_Iic (K : Set ℝ) (t₀ : ℝ) (c : ℝ≥0) (T : ℝ) :
    pastWindow K t₀ c T ⊆ Iic 0 :=
  fun _ ht => ht.2.2

/-- The tangent window of a flow is the window of its closed past. -/
theorem _root_.Bamler.MetricFlow.tangentWindow_eq_pastWindow (I : Set ℝ) (t₀ : ℝ) (c : ℝ≥0)
    (T : ℝ) : tangentWindow I t₀ c T = pastWindow (I ∩ Iic t₀) t₀ c T := rfl

/-- The window is all of `[-T, 0]` once the ambient time set contains `[t₀ - T / c², t₀]`. -/
theorem pastWindow_eq_Icc {t₀ : ℝ} {c : ℝ≥0} [NeZero c] {T : ℝ}
    (hW : Icc (t₀ - T / (c : ℝ) ^ 2) t₀ ⊆ K) : pastWindow K t₀ c T = Icc (-T) 0 :=
  inter_eq_right.mpr (Icc_subset_shiftTimes (c := c) (T := t₀) T hW)

/-- If the ambient windows `[t₀ - T/λ_k², t₀]` eventually lie in `K`, the rescaled missing
ambient times have vanishing local density at depth `T`. -/
theorem tendsto_volume_diff_pastWindow {t₀ : ℝ} {scale : ℕ → ℝ≥0} [∀ k, NeZero (scale k)]
    {T : ℝ} (hW : ∀ᶠ k in atTop, Icc (t₀ - T / (scale k : ℝ) ^ 2) t₀ ⊆ K) :
    Tendsto (fun k => volume (Icc (-T) 0 \ pastWindow K t₀ (scale k) T)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hW] with k hk
  rw [pastWindow_eq_Icc hk, sdiff_self, measure_empty]

/-- **Windows from density.** If the ambient time set `K` is an interval containing `t₀`, and the
rescaled missing ambient times at depth `2T` eventually have volume less than `T`, then the
windows `[t₀ - T/λ_k², t₀]` eventually lie in `K`. -/
theorem eventually_Icc_subset_of_tendsto_volume_diff_pastWindow (hK : K.OrdConnected)
    {t₀ : ℝ} (ht₀ : t₀ ∈ K) {scale : ℕ → ℝ≥0} [∀ k, NeZero (scale k)] {T : ℝ} (hT : 0 < T)
    (hd : Tendsto (fun k => volume (Icc (-(2 * T)) 0 \ pastWindow K t₀ (scale k) (2 * T)))
      atTop (𝓝 0)) :
    ∀ᶠ k in atTop, Icc (t₀ - T / (scale k : ℝ) ^ 2) t₀ ⊆ K := by
  filter_upwards [hd.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hT))] with k hk
  set c := scale k
  have hc : 0 < (c : ℝ) ^ 2 := sq_scale_pos
  obtain ⟨s, hs, hsT⟩ : ∃ s ∈ pastWindow K t₀ c (2 * T), s < -T := by
    by_contra hne
    simp only [not_exists, not_and, not_lt] at hne
    refine (lt_irrefl (ENNReal.ofReal T)) (lt_of_le_of_lt ?_ hk)
    calc ENNReal.ofReal T = volume (Ico (-(2 * T)) (-T)) := by
          rw [Real.volume_Ico]; congr 1; ring
      _ ≤ volume (Icc (-(2 * T)) 0 \ pastWindow K t₀ c (2 * T)) := measure_mono fun s hs' =>
          ⟨⟨hs'.1, by linarith [hs'.2]⟩, fun hw => (not_le.mpr hs'.2) (hne s hw)⟩
  have hsK : t₀ + s / (c : ℝ) ^ 2 ∈ K := mem_shiftTimes.mp hs.1
  have hlt : t₀ + s / (c : ℝ) ^ 2 ≤ t₀ - T / (c : ℝ) ^ 2 := by
    have : s / (c : ℝ) ^ 2 ≤ -T / (c : ℝ) ^ 2 := div_le_div_of_nonneg_right hsT.le hc.le
    rw [neg_div] at this
    linarith
  exact (Icc_subset_Icc_left hlt).trans (hK.out hsK ht₀)

/-- The intrinsic distance at scale `c` and depth `T` between the rescaling
`R^{-t₀,c}` of a pair `R` over `K` and a pair `Q` over `(-∞, 0]`, on their common window: the
rescaled ambient time set of `R` inside `[-T, 0]`. -/
def pastTangentDistance (R : MetricFlowPair.{u} K) (t₀ : ℝ) (Q : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (c : ℝ≥0) [NeZero c] (T : ℝ) : ℝ≥0∞ :=
  fDistance ((R.shiftRescale t₀ c).restrict (pastWindow_subset_domain K t₀ c T))
    (Q.restrict (pastWindow_subset_Iic K t₀ c T)) ∅

/-- Journal Definition 6.22, with journal Remark 6.23 (Inventiones p. 1223), for a pair `R` over
an ambient time set `K` based at the time `t₀` (the pair of the past of a point at `t₀`), along
given nonzero scales: `Q ∈ 𝔽^*_{(-∞,0]}`; for every `T > 0` the rescalings `R^{-t₀,λ_k}`
converge to `Q` on the common window in `[-T, 0]`; and the rescaled missing AMBIENT times have
vanishing local density at every depth. -/
def IsPastTangentAlong (R : MetricFlowPair.{u} K) (t₀ : ℝ) (Q : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (scale : ℕ → ℝ≥0) [∀ k, NeZero (scale k)] : Prop :=
  Q.HasSingletonSlice 0 ∧
    (∀ T : ℝ, 0 < T → Tendsto (fun k => R.pastTangentDistance t₀ Q (scale k) T) atTop (𝓝 0)) ∧
    ∀ T : ℝ, 0 < T →
      Tendsto (fun k => volume (Icc (-T) 0 \ pastWindow K t₀ (scale k) T)) atTop (𝓝 0)

variable {R : MetricFlowPair.{u} K} {t₀ : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {scale : ℕ → ℝ≥0} [hs : ∀ k, NeZero (scale k)]

/-- Tangent convergence of rescalings passes to every subsequence of the scales. -/
theorem IsPastTangentAlong.comp_strictMono (h : R.IsPastTangentAlong t₀ Q scale) {g : ℕ → ℕ}
    (hg : StrictMono g) : @IsPastTangentAlong K R t₀ Q (scale ∘ g) (fun k => hs (g k)) :=
  ⟨h.1, fun T hT => (h.2.1 T hT).comp hg.tendsto_atTop,
    fun T hT => (h.2.2 T hT).comp hg.tendsto_atTop⟩

/-- **Windows from density.** For a pair over an interval ambient time set containing `t₀`,
tangent convergence of the rescalings forces every window `[t₀ - T/λ_k², t₀]` to lie eventually
in the ambient time set. -/
theorem IsPastTangentAlong.eventually_Icc_subset (h : R.IsPastTangentAlong t₀ Q scale)
    (hK : K.OrdConnected) (ht₀ : t₀ ∈ K) (T : ℝ) (hT : 0 < T) :
    ∀ᶠ k in atTop, Icc (t₀ - T / (scale k : ℝ) ^ 2) t₀ ⊆ K :=
  eventually_Icc_subset_of_tendsto_volume_diff_pastWindow hK ht₀ hT (h.2.2 _ (by positivity))

end PastPair

/-- Journal Definition 6.22 for flows is the past-pair definition for the pointed past pair. -/
theorem _root_.Bamler.MetricFlow.isTangentFlowAlong_iff_isPastTangentAlong {I : Set ℝ}
    (F : MetricFlow.{u} I) (t₀ : I) (x₀ : F.Slice t₀) (Q : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (scale : ℕ → ℝ≥0) [∀ k, NeZero (scale k)] :
    F.IsTangentFlowAlong t₀ x₀ Q scale ↔ (F.pointedPastPair t₀ x₀).IsPastTangentAlong t₀ Q scale :=
  Iff.rfl

/-- The tangent distance of a flow is the past-pair tangent distance of its pointed past pair. -/
theorem _root_.Bamler.MetricFlow.tangentDistance_eq_pastTangentDistance {I : Set ℝ}
    (F : MetricFlow.{u} I) (t₀ : I) (x₀ : F.Slice t₀) (Q : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (c : ℝ≥0) [NeZero c] (T : ℝ) :
    F.tangentDistance t₀ x₀ Q c T = (F.pointedPastPair t₀ x₀).pastTangentDistance t₀ Q c T :=
  rfl

section Point

variable {I : Set ℝ}

/-- Journal Definition 6.22 for a point `x₀ ∈ 𝒳_{t₀}` of a metric flow PAIR over `I`, along given
nonzero scales: the rescalings of the pair of the past of `x₀` over the closed past of the
AMBIENT time set (`MetricFlowPair.pointedPast`) converge to `Q` in the sense of
`IsPastTangentAlong`. -/
def IsTangentFlowAlong (P : MetricFlowPair.{u} I) (t₀ : P.times) (x₀ : P.flow.Slice t₀)
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) (scale : ℕ → ℝ≥0) [∀ k, NeZero (scale k)] : Prop :=
  (P.pointedPast t₀ x₀).IsPastTangentAlong t₀ Q scale

/-- Journal Definition 6.22: `Q` is a tangent flow of the metric flow pair at `x₀ ∈ 𝒳_{t₀}`. -/
def IsTangentFlowAt (P : MetricFlowPair.{u} I) (t₀ : P.times) (x₀ : P.flow.Slice t₀)
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) : Prop :=
  ∃ (scale : ℕ → ℝ≥0) (h : ∀ k, NeZero (scale k)),
    Tendsto (fun k => (scale k : ℝ)) atTop atTop ∧ @IsTangentFlowAlong I P t₀ x₀ Q scale h

/-- Journal Definition 6.22: `Q` is a tangent flow of the metric flow pair at infinity, based at
`x₀ ∈ 𝒳_{t₀}`. -/
def IsTangentFlowAtInfinity (P : MetricFlowPair.{u} I) (t₀ : P.times) (x₀ : P.flow.Slice t₀)
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) : Prop :=
  ∃ (scale : ℕ → ℝ≥0) (h : ∀ k, NeZero (scale k)),
    Tendsto (fun k => (scale k : ℝ)) atTop (𝓝 0) ∧ @IsTangentFlowAlong I P t₀ x₀ Q scale h

variable {P : MetricFlowPair.{u} I} {t₀ : P.times} {x₀ : P.flow.Slice t₀}
  {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} {scale : ℕ → ℝ≥0} [hs : ∀ k, NeZero (scale k)]

/-- Tangent convergence along scales passes to every subsequence of the scales. -/
theorem IsTangentFlowAlong.comp_strictMono (h : P.IsTangentFlowAlong t₀ x₀ Q scale) {g : ℕ → ℕ}
    (hg : StrictMono g) : @IsTangentFlowAlong I P t₀ x₀ Q (scale ∘ g) (fun k => hs (g k)) :=
  IsPastTangentAlong.comp_strictMono h hg

/-- A tangent flow along scales tending to infinity is a tangent flow. -/
theorem IsTangentFlowAlong.isTangentFlowAt (h : P.IsTangentFlowAlong t₀ x₀ Q scale)
    (hscale : Tendsto (fun k => (scale k : ℝ)) atTop atTop) : P.IsTangentFlowAt t₀ x₀ Q :=
  ⟨scale, hs, hscale, h⟩

/-- A tangent flow along scales tending to zero is a tangent flow at infinity. -/
theorem IsTangentFlowAlong.isTangentFlowAtInfinity (h : P.IsTangentFlowAlong t₀ x₀ Q scale)
    (hscale : Tendsto (fun k => (scale k : ℝ)) atTop (𝓝 0)) :
    P.IsTangentFlowAtInfinity t₀ x₀ Q :=
  ⟨scale, hs, hscale, h⟩

/-- Every tangent flow of a pair lies in `𝔽^*_{(-∞,0]}`: its terminal slice is a single
point. -/
theorem IsTangentFlowAt.hasSingletonSlice (h : P.IsTangentFlowAt t₀ x₀ Q) :
    Q.HasSingletonSlice 0 := by
  obtain ⟨_, _, _, h⟩ := h
  exact h.1

/-- **Windows from density** for a pair over an interval: a tangent flow at a point forces every
window `[t₀ - T/λ_k², t₀]` to lie eventually in the AMBIENT time set. -/
theorem IsTangentFlowAlong.eventually_Icc_subset (h : P.IsTangentFlowAlong t₀ x₀ Q scale)
    (hI : I.OrdConnected) (T : ℝ) (hT : 0 < T) :
    ∀ᶠ k in atTop, Icc ((t₀ : ℝ) - T / (scale k : ℝ) ^ 2) t₀ ⊆ I :=
  (IsPastTangentAlong.eventually_Icc_subset h (hI.inter ordConnected_Iic)
    ⟨P.subset t₀.2, mem_Iic.mpr le_rfl⟩ T hT).mono fun _ hk => hk.trans inter_subset_left

end Point

end Bamler.MetricFlowPair
