/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularPartPartitionOfUnity
import RicciFlow.Analysis.Manifold.ChartCoverPartitionOfUnity
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Proof of child (P): a smooth partition of unity on an open set of a spacetime

Proves `regularPartPartitionOfUnity : RegularPartPartitionOfUnityStatement`.

A Ricci flow spacetime has no `ChartedSpace` instance (its charts have varying dimension and
time intervals with possible boundary), so we work with the predicate `IsChartSmoothAt 𝓢 f z`:
`f` is smooth near `z` when read through every atlas chart, in the sense of the frozen statement
(a smooth function on a neighbourhood in `M' × ℝ` agreeing with `f ∘ φ` at chart points).

* `isChartSmoothAt_localFunctionClass`: this predicate is local and closed under constants,
  `+`, `-`, `*` (`RicciFlow.Analysis.LocalFunctionClass`).
* `isChartSmoothAt_extend`: a function `g` smooth on `M' × ℝ` of one atlas chart `φ`, pushed to
  the spacetime by zero extension, is chart-smooth at every point, provided it vanishes near
  every point outside the range of `φ`. The chart change is `(y, s) ↦ (χ y, s)` by
  `SpacetimeChart.Compatible`.
* `exists_Icc_nhds_of_ordConnected`: a compact interval neighbourhood of a point of an interval,
  inside the interval (it may be a one-sided neighbourhood at an end point).
* `exists_chartBump`: every point of an open set `V` carries a chart-smooth bump with values in
  `[0, 1]`, equal to `1` near the point, with closed support in `V`: a product of a smooth bump
  on `M'` and a bump in time, read in a chart and extended by zero; its support lies in the
  image of a compact set of `M' × I'`, which is closed in the Hausdorff spacetime.

The partition itself is `RicciFlow.Analysis.exists_partition_of_localBumps`.
-/

set_option autoImplicit false

open Set Filter Function
open scoped Manifold Topology ContDiff

universe u

namespace RicciFlow.Bamler.Structure

open RicciFlow.Geometry RicciFlow.Analysis

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]

/-- **Chart smoothness at a point.** `f` is smooth near `z` when read through every atlas chart:
for every chart point `p` over `z` there is a function smooth on a neighbourhood `V` of
`(p.1, p.2)` in `M' × ℝ` that agrees with `f ∘ φ` at the chart points in `V`. -/
def IsChartSmoothAt (𝓢 : RicciFlowSpacetime I 𝓜) (f : 𝓜 → ℝ) (z : 𝓜) : Prop :=
  ∀ φ ∈ 𝓢.atlas, ∀ p : φ.Carrier × φ.times, φ.toFun p = z →
    ∃ w : φ.Carrier × ℝ → ℝ, ∃ V ∈ 𝓝 (p.1, (p.2 : ℝ)),
      ContMDiffOn ((𝓡 φ.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ w V ∧
      ∀ q : φ.Carrier × φ.times, (q.1, (q.2 : ℝ)) ∈ V → w (q.1, q.2) = f (φ.toFun q)

/-- A neighbourhood of a chart image point pulls back to a neighbourhood in `M' × ℝ`. -/
theorem chart_exists_nhds_of_mem_nhds {time : 𝓜 → ℝ} (φ : SpacetimeChart I 𝓜 time)
    (p : φ.Carrier × φ.times) {N : Set 𝓜} (hN : N ∈ 𝓝 (φ.toFun p)) :
    ∃ B ∈ 𝓝 (p.1, (p.2 : ℝ)), ∀ q : φ.Carrier × φ.times, (q.1, (q.2 : ℝ)) ∈ B →
      φ.toFun q ∈ N := by
  have hind : Topology.IsInducing fun q : φ.Carrier × φ.times => (q.1, (q.2 : ℝ)) :=
    Topology.IsInducing.id.prodMap Topology.IsInducing.subtypeVal
  have h1 : φ.toFun ⁻¹' N ∈ 𝓝 p := φ.isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds hN
  rw [hind.nhds_eq_comap, mem_comap] at h1
  obtain ⟨B, hB, hBN⟩ := h1
  exact ⟨B, hB, fun q hq => hBN hq⟩

/-- **Chart smoothness is a local function class.** -/
theorem isChartSmoothAt_localFunctionClass (𝓢 : RicciFlowSpacetime I 𝓜) :
    LocalFunctionClass (IsChartSmoothAt 𝓢) where
  congr := by
    intro f g z hfg hf φ hφ p hp
    subst hp
    obtain ⟨w, V, hV, hw, hwf⟩ := hf φ hφ p rfl
    obtain ⟨B, hB, hBN⟩ := chart_exists_nhds_of_mem_nhds φ p hfg
    refine ⟨w, V ∩ B, inter_mem hV hB, hw.mono inter_subset_left, fun q hq => ?_⟩
    rw [hwf q hq.1]
    exact hBN q hq.2
  const := by
    intro c z φ _ p _
    exact ⟨fun _ => c, univ, univ_mem, contMDiffOn_const, fun _ _ => rfl⟩
  add := by
    intro f g z hf hg φ hφ p hp
    obtain ⟨w₁, V₁, hV₁, hw₁, hwf₁⟩ := hf φ hφ p hp
    obtain ⟨w₂, V₂, hV₂, hw₂, hwf₂⟩ := hg φ hφ p hp
    refine ⟨fun r => w₁ r + w₂ r, V₁ ∩ V₂, inter_mem hV₁ hV₂,
      (hw₁.mono inter_subset_left).add (hw₂.mono inter_subset_right), fun q hq => ?_⟩
    simp only [Pi.add_apply, hwf₁ q hq.1, hwf₂ q hq.2]
  sub := by
    intro f g z hf hg φ hφ p hp
    obtain ⟨w₁, V₁, hV₁, hw₁, hwf₁⟩ := hf φ hφ p hp
    obtain ⟨w₂, V₂, hV₂, hw₂, hwf₂⟩ := hg φ hφ p hp
    refine ⟨fun r => w₁ r - w₂ r, V₁ ∩ V₂, inter_mem hV₁ hV₂,
      (hw₁.mono inter_subset_left).sub (hw₂.mono inter_subset_right), fun q hq => ?_⟩
    simp only [Pi.sub_apply, hwf₁ q hq.1, hwf₂ q hq.2]
  mul := by
    intro f g z hf hg φ hφ p hp
    obtain ⟨w₁, V₁, hV₁, hw₁, hwf₁⟩ := hf φ hφ p hp
    obtain ⟨w₂, V₂, hV₂, hw₂, hwf₂⟩ := hg φ hφ p hp
    refine ⟨fun r => w₁ r * w₂ r, V₁ ∩ V₂, inter_mem hV₁ hV₂,
      (hw₁.mono inter_subset_left).mul (hw₂.mono inter_subset_right), fun q hq => ?_⟩
    simp only [Pi.mul_apply, hwf₁ q hq.1, hwf₂ q hq.2]

/-- **A function smooth in one chart, extended by zero, is chart-smooth everywhere**, provided
it vanishes near every point outside the range of the chart. -/
theorem isChartSmoothAt_extend (𝓢 : RicciFlowSpacetime I 𝓜) {φ : SpacetimeChart I 𝓜 𝓢.time}
    (hφ : φ ∈ 𝓢.atlas) {g : φ.Carrier × ℝ → ℝ}
    (hg : ContMDiff ((𝓡 φ.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ g)
    (hvan : ∀ z ∉ range φ.toFun,
      extend φ.toFun (fun q => g (q.1, (q.2 : ℝ))) 0 =ᶠ[𝓝 z] 0) (z : 𝓜) :
    IsChartSmoothAt 𝓢 (extend φ.toFun (fun q => g (q.1, (q.2 : ℝ))) 0) z := by
  by_cases hz : z ∈ range φ.toFun
  · intro ψ hψ q hq
    obtain ⟨p', hp'⟩ := hz
    obtain ⟨χ, U, J, hU, hqU, -, hJ, -, hJφ, hχ, -, htrans⟩ :=
      𝓢.compatible ψ hψ φ hφ q p' (hq.trans hp'.symm)
    obtain ⟨O, hO, hqO, hOJ⟩ := mem_nhdsWithin.1 hJ
    refine ⟨fun r => g (χ r.1, r.2), U ×ˢ O, prod_mem_nhds (hU.mem_nhds hqU) (hO.mem_nhds hqO),
      ?_, fun q' hq' => ?_⟩
    · have hfst : ContMDiffOn ((𝓡 ψ.dim).prod 𝓘(ℝ, ℝ)) (𝓡 ψ.dim) ∞
          (Prod.fst : ψ.Carrier × ℝ → ψ.Carrier) (U ×ˢ O) := contMDiff_fst.contMDiffOn
      have hsnd : ContMDiffOn ((𝓡 ψ.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (Prod.snd : ψ.Carrier × ℝ → ℝ) (U ×ˢ O) := contMDiff_snd.contMDiffOn
      have hmap := (hχ.contMDiffOn.comp hfst fun r hr => hr.1).prodMk hsnd
      exact hg.comp_contMDiffOn hmap
    · have hsJ : (q'.2 : ℝ) ∈ J := hOJ ⟨hq'.2, ψ.times_subset q'.2.2⟩
      have h1 : ψ.toFun q' = φ.toFun (χ q'.1, ⟨q'.2, hJφ hsJ⟩) :=
        htrans q'.1 hq'.1 q'.2 q'.2.2 (hJφ hsJ) hsJ
      rw [h1, φ.isOpenEmbedding.injective.extend_apply]
  · intro ψ hψ q hq
    subst hq
    refine (isChartSmoothAt_localFunctionClass 𝓢).congr (hvan _ hz).symm ?_ ψ hψ q rfl
    exact (isChartSmoothAt_localFunctionClass 𝓢).const 0 _

/-- **A compact interval neighbourhood inside an interval.** For an interval `J ∋ t` and
`r > 0` there is `[a, b] ⊆ J ∩ (t - r, t + r)` containing every point of `J` within `ρ` of `t`,
for some `ρ > 0`. -/
theorem exists_Icc_nhds_of_ordConnected {J : Set ℝ} (hJ : J.OrdConnected) {t r : ℝ}
    (ht : t ∈ J) (hr : 0 < r) :
    ∃ a b ρ : ℝ, 0 < ρ ∧ Icc a b ⊆ J ∩ Ioo (t - r) (t + r) ∧
      ∀ s ∈ J, |s - t| < ρ → s ∈ Icc a b := by
  have hleft : ∃ a ρ : ℝ, 0 < ρ ∧ a ∈ J ∧ t - r < a ∧
      ∀ s ∈ J, |s - t| < ρ → a ≤ s := by
    by_cases h : ∃ s ∈ J, t - r < s ∧ s < t
    · obtain ⟨a, haJ, ha1, ha2⟩ := h
      refine ⟨a, t - a, by linarith, haJ, ha1, fun s _ hs => ?_⟩
      have := (abs_lt.1 hs).1
      linarith
    · refine ⟨t, r, hr, ht, by linarith, fun s hs hst => ?_⟩
      by_contra hlt
      have := (abs_lt.1 hst).1
      exact h ⟨s, hs, by linarith, by linarith⟩
  have hright : ∃ b ρ : ℝ, 0 < ρ ∧ b ∈ J ∧ b < t + r ∧
      ∀ s ∈ J, |s - t| < ρ → s ≤ b := by
    by_cases h : ∃ s ∈ J, t < s ∧ s < t + r
    · obtain ⟨b, hbJ, hb1, hb2⟩ := h
      refine ⟨b, b - t, by linarith, hbJ, hb2, fun s _ hs => ?_⟩
      have := (abs_lt.1 hs).2
      linarith
    · refine ⟨t, r, hr, ht, by linarith, fun s hs hst => ?_⟩
      by_contra hlt
      have := (abs_lt.1 hst).2
      exact h ⟨s, hs, by linarith, by linarith⟩
  obtain ⟨a, ρ₁, hρ₁, haJ, ha1, ha⟩ := hleft
  obtain ⟨b, ρ₂, hρ₂, hbJ, hb1, hb⟩ := hright
  refine ⟨a, b, min ρ₁ ρ₂, lt_min hρ₁ hρ₂,
    fun s hs => ⟨hJ.out haJ hbJ hs, by linarith [hs.1], by linarith [hs.2]⟩,
    fun s hsJ hst => ⟨ha s hsJ (hst.trans_le (min_le_left _ _)),
      hb s hsJ (hst.trans_le (min_le_right _ _))⟩⟩

/-- **Chart-smooth bumps.** Every point `x` of an open set `V` of the spacetime carries a
chart-smooth function with values in `[0, 1]`, equal to `1` near `x`, whose support has
closure inside `V`. -/
theorem exists_chartBump (𝓢 : RicciFlowSpacetime I 𝓜) {V : Set 𝓜} (hV : IsOpen V) {x : 𝓜}
    (hx : x ∈ V) :
    ∃ bf : 𝓜 → ℝ, (∀ z, 0 ≤ bf z) ∧ (∀ z, bf z ≤ 1) ∧ (∀ z, IsChartSmoothAt 𝓢 bf z) ∧
      bf =ᶠ[𝓝 x] 1 ∧ closure (support bf) ⊆ V := by
  have := 𝓢.t2Space
  obtain ⟨φ, hφ, ⟨y₀, t₀⟩, hp⟩ := 𝓢.exists_mem_range x
  have hp' : φ.toFun (y₀, t₀) = x := hp
  subst hp'
  -- a product neighbourhood `A × T` of the chart point inside `φ⁻¹ V`
  have hU : φ.toFun ⁻¹' V ∈ 𝓝 (y₀, t₀) :=
    φ.isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds hx)
  obtain ⟨A, hA, T, hT, hAT⟩ := mem_nhds_prod_iff.1 hU
  obtain ⟨r', hr', hr'T⟩ := Metric.mem_nhds_iff.1 hT
  obtain ⟨lo, hi, ρ, hρ, hab, hρab⟩ :=
    exists_Icc_nhds_of_ordConnected φ.ordConnected_times t₀.2 hr'
  -- the two bumps
  obtain ⟨f, -, hfA⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 φ.dim) y₀).mem_iff.1 hA
  obtain ⟨c, hcIn, hcOut⟩ : ∃ c : ContDiffBump (t₀ : ℝ), c.rIn = ρ / 2 ∧ c.rOut = ρ :=
    ⟨⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩, rfl, rfl⟩
  have hg : ContMDiff ((𝓡 φ.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun r : φ.Carrier × ℝ => f r.1 * c r.2 :=
    (f.contMDiff.comp contMDiff_fst).mul (c.contDiff.contMDiff.comp contMDiff_snd)
  obtain ⟨bf, hbf⟩ : ∃ bf : 𝓜 → ℝ,
      bf = extend φ.toFun (fun q : φ.Carrier × φ.times => f q.1 * c (q.2 : ℝ)) 0 := ⟨_, rfl⟩
  have hbφ : ∀ q, bf (φ.toFun q) = f q.1 * c q.2 := fun q => by
    rw [hbf]
    exact φ.isOpenEmbedding.injective.extend_apply _ _ q
  have hbout : ∀ z ∉ range φ.toFun, bf z = 0 := fun z hz => by
    rw [hbf]
    exact extend_apply' _ _ _ hz
  -- the support lies in the image of a compact set
  obtain ⟨K, hKdef⟩ : ∃ K : Set (φ.Carrier × φ.times),
      K = tsupport f ×ˢ (Subtype.val ⁻¹' Icc lo hi) := ⟨_, rfl⟩
  have hK : IsCompact K := by
    rw [hKdef]
    refine IsCompact.prod f.hasCompactSupport ?_
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 fun s hs => (hab hs).1]
    exact isCompact_Icc
  have hKc : IsClosed (φ.toFun '' K) := (hK.image φ.isOpenEmbedding.continuous).isClosed
  have hsupp : support bf ⊆ φ.toFun '' K := by
    intro z hz
    by_cases hzr : z ∈ range φ.toFun
    · obtain ⟨q, rfl⟩ := hzr
      rw [mem_support, hbφ] at hz
      have hc : (q.2 : ℝ) ∈ support c := right_ne_zero_of_mul hz
      rw [c.support_eq, hcOut, Metric.mem_ball, Real.dist_eq] at hc
      refine ⟨q, ?_, rfl⟩
      rw [hKdef]
      exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz), hρab q.2 q.2.2 hc⟩
    · exact (hz (hbout z hzr)).elim
  have hKV : φ.toFun '' K ⊆ V := by
    rintro _ ⟨q, hq, rfl⟩
    rw [hKdef] at hq
    obtain ⟨hq1, hq2⟩ := hq
    have hq2' : (q.2 : ℝ) ∈ Icc lo hi := hq2
    have h2 := (hab hq2').2
    have hball : q.2 ∈ Metric.ball t₀ r' := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      constructor <;> linarith [h2.1, h2.2]
    have hqAT : q ∈ A ×ˢ T := ⟨hfA hq1, hr'T hball⟩
    exact hAT hqAT
  have hvan : ∀ z ∉ range φ.toFun, bf =ᶠ[𝓝 z] 0 := by
    intro z hz
    have hzK : z ∉ φ.toFun '' K := fun h => hz (image_subset_range _ _ h)
    filter_upwards [hKc.isOpen_compl.mem_nhds hzK] with w hw
    exact notMem_support.1 fun h => hw (hsupp h)
  refine ⟨bf, fun z => ?_, fun z => ?_, fun z => ?_, ?_, (closure_minimal hsupp hKc).trans hKV⟩
  · by_cases hz : z ∈ range φ.toFun
    · obtain ⟨q, rfl⟩ := hz
      rw [hbφ]
      exact mul_nonneg f.nonneg c.nonneg
    · exact le_of_eq (hbout z hz).symm
  · by_cases hz : z ∈ range φ.toFun
    · obtain ⟨q, rfl⟩ := hz
      rw [hbφ]
      exact (mul_le_mul_of_nonneg_right f.le_one c.nonneg).trans (by rw [one_mul]; exact c.le_one)
    · exact (hbout z hz).le.trans zero_le_one
  · rw [hbf] at hvan ⊢
    exact isChartSmoothAt_extend 𝓢 hφ hg hvan z
  · have hc1 : {s : φ.times | c s = 1} ∈ 𝓝 t₀ :=
      Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
        (Metric.closedBall_mem_nhds (t₀ : ℝ) (half_pos hρ)))
        fun s hs => c.one_of_mem_closedBall (by rw [hcIn]; exact hs)
    rw [← φ.isOpenEmbedding.map_nhds_eq, EventuallyEq, eventually_map]
    have hf1 : {y | f y = 1} ∈ 𝓝 y₀ := f.eventuallyEq_one
    filter_upwards [prod_mem_nhds hf1 hc1] with q hq
    have h1 : f q.1 = 1 := hq.1
    have h2 : c q.2 = 1 := hq.2
    rw [hbφ, Pi.one_apply, h1, h2, one_mul]

/-- **Child (P), proved: a smooth partition of unity on an open set of a spacetime.** -/
theorem regularPartPartitionOfUnity : RegularPartPartitionOfUnityStatement.{u} := by
  intro I 𝓜 _ 𝓢 S _ hSc _ ι _ W hW _ hcov
  have := hSc
  obtain ⟨wt, h0, hcl, hlf, hsum, hP⟩ :=
    exists_partition_of_localBumps (isChartSmoothAt_localFunctionClass 𝓢) (S := S) W
      fun x hx => by
        obtain ⟨β, hβ⟩ := mem_iUnion.1 (hcov hx)
        obtain ⟨bf, hb0, hb1, hbP, hbone, hbW⟩ := exists_chartBump 𝓢 (hW β) hβ
        exact ⟨β, bf, hb0, hb1, hbP, hbone, hbW⟩
  exact ⟨wt, h0, hcl, hlf, hsum, fun β φ hφ p hp => hP β _ hp φ hφ p rfl⟩

end RicciFlow.Bamler.Structure
