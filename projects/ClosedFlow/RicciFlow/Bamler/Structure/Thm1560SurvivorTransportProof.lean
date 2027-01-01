/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560NashConstancyProof
import RicciFlow.Bamler.Structure.Thm1560SurvivalLeavesProof
import RicciFlow.Bamler.MetricFlow.ChartRealizationProof
import RicciFlow.Bamler.MetricFlow.SliceMeasurableEmbedding

/-! # The survival map transports the kernel on survivors (Claim 15.65)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Claim 15.65
(`Cl_traj_dt_exist_unti_t_star`, l.5520–5572): `eq_partial_tf_f_0` and the Fubini step behind
`eq_need_show_dt_NN_0` (l.5530–5541). This file proves the frozen child
`Thm1560SurvivorTransportStatement` (`Thm1560NashConstancyProof.lean`) with no new children.

## Proof

Write `s₁ = 𝔱(x) - τ`, `x' = x(t)`, `s₂ = 𝔱(x') - τ = t - τ`, `S₁ ⊆ ℛ_{s₁}` the survivors until
`s₂` and `S₂ ⊆ ℛ_{s₂}` those until `s₁`.

1. `thm1560SurvEquiv`: `Φ : y ↦ y(s₂)` is a bijection `S₁ ≃ S₂` (survival is symmetric).
2. `thm1560_kernel_survivalPoint_eq`: `K(x'; Φ y) = K(x; y)`, since
   `β ↦ K(x(𝔱(x) + β); y(s₁ + β))` has zero derivative (`eq_K_dt_invariant`, through
   `thm1560_hasDerivAt_kernel_diag`) between `0` and `t - 𝔱(x)`, of either sign.
3. `thm1560_exists_flowBox`: near every `y ∈ S₁` the flow-box regular chart
   (`RegularChart.flowBox`) on a time interval `(lo, hi) ⊆ (a, 0)` containing `s₁`, `s₂` has
   lines that are worldlines, so `Φ (c(p, s₁)) = c(p, s₂)`.
4. `thm1560_metric_eq_of_ricciFlat`: `Ric = 0` makes the chart metric static, so with
   `ν = K dg` on `ℛ_s` (Bamler II, Theorem 9.12(f),
   `comap_kernel_eq_withDensity_regularPartHeatKernel`) and step 2,
   `c_{s₁}^* ν_{x;s₁} = c_{s₂}^* ν_{x';s₂}`.
5. The chart images are open (left-accumulation times), so `S₁`, `S₂` are open, hence
   measurable, and countably many charts cover `S₁` (Lindelöf).
   `integral_subtype_eq_of_chart_cover` makes `Φ` a measure-preserving measurable equivalence
   of the restricted measures and transports the integral of `g ∘ K` for **every** `g`, junk
   Bochner values included.

## Faithfulness notes

* The statement is true as frozen: `S₁` and `S₂` are open in their slices, the survival map is
  a bijection `S₁ → S₂` with the frozen time conventions (`s₂ = 𝔱(x') - τ` and `𝔱(x') = t`), and
  no integrability or measurability of `g` is needed.
* Of the setting hypotheses only `R.times = (-∞, 0]` (from `IsLimitRowSlabLimit`), chart
  compatibility, `Ric = 0` and the kernel identity on `ℛ_{(a,0)}` are used; `Δ ≥ 3`,
  `Lem1527Statement`, `CanonicalSplittingRegularity` and the `Setting` are not needed here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.MetricFlow
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf)
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## The abstract transport over a countable chart cover -/

/-- **Integrals over subtypes are transported along a chartwise measure-preserving bijection.**
Let `e : X ≃ Y` be a bijection of measurable sets, and `aᵢ, bᵢ : Cᵢ → α, β` (countably many)
measurable embeddings with `e (aᵢ p) = bᵢ p` whenever `aᵢ p ∈ X`, whose ranges `aᵢ(Cᵢ)` cover
`X`, and with `aᵢ^* μ = bᵢ^* ν`. Then `∫_X G ∘ e dμ = ∫_Y G dν` for every `G`, junk Bochner values
included (`e` is a measure-preserving measurable equivalence). -/
theorem integral_subtype_eq_of_chart_cover {α β ι : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable ι] {X : Set α} {Y : Set β}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) (e : X ≃ Y) {C : ι → Type*}
    [∀ i, MeasurableSpace (C i)] (a : ∀ i, C i → α) (b : ∀ i, C i → β)
    (ha : ∀ i, MeasurableEmbedding (a i)) (hb : ∀ i, MeasurableEmbedding (b i))
    (hcov : ∀ x : X, ∃ i p, a i p = x)
    (hab : ∀ i p (hp : a i p ∈ X), ((e ⟨a i p, hp⟩ : Y) : β) = b i p)
    (μ : Measure α) (ν : Measure β) (hμν : ∀ i, μ.comap (a i) = ν.comap (b i))
    (G : Y → ℝ) :
    ∫ x : X, G (e x) ∂μ.comap Subtype.val = ∫ y : Y, G y ∂ν.comap Subtype.val := by
  have hXe := MeasurableEmbedding.subtype_coe hX
  have hYe := MeasurableEmbedding.subtype_coe hY
  -- the image of a set under `e`, read through the charts
  have himg : ∀ D : Set X, Subtype.val '' (e '' D) =
      ⋃ i, b i '' (a i ⁻¹' (Subtype.val '' D)) := by
    intro D
    ext z
    simp only [mem_image, mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨_, ⟨x, hxD, rfl⟩, rfl⟩
      obtain ⟨i, p, hp⟩ := hcov x
      have hpX : a i p ∈ X := hp ▸ x.2
      refine ⟨i, p, ⟨x, hxD, hp.symm⟩, ?_⟩
      rw [← hab i p hpX]
      congr 2
      exact Subtype.ext hp
    · rintro ⟨i, p, ⟨x, hxD, hx⟩, rfl⟩
      have hpX : a i p ∈ X := hx ▸ x.2
      refine ⟨e x, ⟨x, hxD, rfl⟩, ?_⟩
      rw [← hab i p hpX]
      congr 2
      exact Subtype.ext hx
  -- the preimage of a set under `e`, read through the charts
  have hpre : ∀ A : Set Y, Subtype.val '' (e ⁻¹' A) =
      ⋃ i, a i '' (b i ⁻¹' (Subtype.val '' A) ∩ a i ⁻¹' X) := by
    intro A
    ext z
    simp only [mem_image, mem_iUnion, mem_preimage, mem_inter_iff]
    constructor
    · rintro ⟨x, hxA, rfl⟩
      obtain ⟨i, p, hp⟩ := hcov x
      have hpX : a i p ∈ X := hp ▸ x.2
      refine ⟨i, p, ⟨⟨e x, hxA, ?_⟩, hpX⟩, hp⟩
      rw [← hab i p hpX]
      congr 2
      exact Subtype.ext hp.symm
    · rintro ⟨i, p, ⟨⟨y, hyA, hy⟩, hpX⟩, rfl⟩
      refine ⟨⟨a i p, hpX⟩, ?_, rfl⟩
      have : e ⟨a i p, hpX⟩ = y := Subtype.ext ((hab i p hpX).trans hy.symm)
      rw [this]
      exact hyA
  have hme : Measurable e := by
    intro A hA
    rw [← hXe.measurableSet_image, hpre]
    exact MeasurableSet.iUnion fun i => (ha i).measurableSet_image' (((hb i).measurable
      (hYe.measurableSet_image' hA)).inter ((ha i).measurable hX))
  have hmes : Measurable e.symm := by
    intro D hD
    rw [← Equiv.image_eq_preimage_symm, ← hYe.measurableSet_image, himg]
    exact MeasurableSet.iUnion fun i => (hb i).measurableSet_image'
      ((ha i).measurable (hXe.measurableSet_image' hD))
  let E : X ≃ᵐ Y := ⟨e, hme, hmes⟩
  set m₁ : Measure X := μ.comap Subtype.val
  set m₂ : Measure Y := ν.comap Subtype.val
  have hU : ∀ i, MeasurableSet (Subtype.val ⁻¹' range (a i) : Set X) := fun i =>
    measurable_subtype_coe (ha i).measurableSet_range
  have hcovU : (⋃ i, (Subtype.val ⁻¹' range (a i) : Set X)) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨i, p, hp⟩ := hcov x
    exact ⟨i, p, hp⟩
  have hm : m₁ = m₂.map E.symm := by
    rw [← Measure.restrict_univ (μ := m₁), ← Measure.restrict_univ (μ := m₂.map E.symm),
      ← hcovU]
    refine (Measure.restrict_iUnion_congr).2 fun i => ?_
    ext D hD
    rw [Measure.restrict_apply hD, Measure.restrict_apply hD, MeasurableEquiv.map_apply]
    set D' : Set X := D ∩ Subtype.val ⁻¹' range (a i)
    set B : Set (C i) := a i ⁻¹' (Subtype.val '' D')
    have h₁ : Subtype.val '' D' = a i '' B := by
      rw [image_preimage_eq_of_subset]
      rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    have h₂ : Subtype.val '' (E.symm ⁻¹' D') = b i '' B := by
      have : (E.symm ⁻¹' D' : Set Y) = e '' D' := (Equiv.image_eq_preimage_symm e D').symm
      rw [this]
      ext z
      constructor
      · rintro ⟨_, ⟨x, hxD, rfl⟩, rfl⟩
        obtain ⟨p, hp⟩ := hxD.2
        have hpX : a i p ∈ X := hp ▸ x.2
        refine ⟨p, ⟨x, hxD, hp.symm⟩, ?_⟩
        rw [← hab i p hpX]
        congr 2
        exact Subtype.ext hp
      · rintro ⟨p, ⟨x, hxD, hx⟩, rfl⟩
        have hpX : a i p ∈ X := hx ▸ x.2
        refine ⟨e x, ⟨x, hxD, rfl⟩, ?_⟩
        rw [← hab i p hpX]
        congr 2
        exact Subtype.ext hx
    rw [hXe.comap_apply, hYe.comap_apply, h₁, h₂, ← (ha i).comap_apply, ← (hb i).comap_apply,
      hμν i]
  have hmap : m₁.map E = m₂ := by
    rw [hm, MeasurableEquiv.map_map_symm]
  rw [← hmap, integral_map_equiv]
  rfl


/-! ## Generic survival facts -/

section Generic

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
  {𝓢 : RicciFlow.Geometry.RicciFlowSpacetime I 𝓜}

/-- Survival is symmetric: if `a` survives until `t'` with `a(t') = b`, then `b` survives back
until `𝔱(a)` with `b(𝔱(a)) = a` (journal Definition 9.3, the same worldline). -/
theorem thm1560_survivesTo_symm {a b : 𝓜} {t' : ℝ} (h : 𝓢.SurvivesTo a t' b) :
    𝓢.SurvivesTo b (𝓢.time a) a := by
  have hb : 𝓢.time b = t' := h.time_eq
  obtain ⟨γ, hγ, ha, hb'⟩ := h
  exact ⟨γ, by rw [hb, uIcc_comm]; exact hγ, by rw [hb]; exact hb', ha⟩

/-- **The survival times are relatively open**: if `x` survives until `t'`, it survives until
every time of a neighbourhood of `t'` in `I` (the chart interval through `x(t')`). -/
theorem thm1560_survivalTimes_mem_nhdsWithin {x : 𝓜} {t' : ℝ}
    (h : t' ∈ 𝓢.survivalTimes x) : 𝓢.survivalTimes x ∈ 𝓝[I] t' := by
  obtain ⟨φ, hφ, ⟨b, ⟨s, hs⟩⟩, hb⟩ := 𝓢.exists_mem_range (𝓢.survivalPoint x t')
  obtain rfl : s = t' := (φ.time_eq_of_apply_eq hb).symm.trans (𝓢.time_survivalPoint h)
  refine mem_of_superset (φ.times_mem_nhdsWithin s hs) fun r hr => ?_
  have h1 := RicciFlow.Geometry.RicciFlowSpacetime.survivesTo_survivalPoint h
  have h2 := RicciFlow.Geometry.RicciFlowSpacetime.survivesTo_chart_of_mem_times hφ b hs hr
  rw [hb] at h2
  exact (thm1560_survivesTo_trans h1 h2).mem_survivalTimes

end Generic

/-- **A function with zero derivative between `0` and `b` takes the same value at both ends.** -/
theorem thm1560_eq_of_hasDerivAt_zero {f : ℝ → ℝ} {b : ℝ} (hc : ContinuousOn f (uIcc 0 b))
    (hd : ∀ β ∈ Ioo (min 0 b) (max 0 b), HasDerivAt f 0 β) : f b = f 0 := by
  rcases lt_trichotomy 0 b with hb | rfl | hb
  · rw [uIcc_of_le hb.le] at hc
    rw [min_eq_left hb.le, max_eq_right hb.le] at hd
    obtain ⟨c, -, hc'⟩ := exists_hasDerivAt_eq_slope f (fun _ => (0 : ℝ)) hb hc hd
    have h2 : (f b - f 0) / (b - 0) = 0 := hc'.symm
    rcases div_eq_zero_iff.1 h2 with h2 | h2
    · linarith
    · exact absurd h2 (by linarith)
  · rfl
  · rw [uIcc_of_ge hb.le] at hc
    rw [min_eq_right hb.le, max_eq_left hb.le] at hd
    obtain ⟨c, -, hc'⟩ := exists_hasDerivAt_eq_slope f (fun _ => (0 : ℝ)) hb hc hd
    have h2 : (f 0 - f b) / (0 - b) = 0 := hc'.symm
    rcases div_eq_zero_iff.1 h2 with h2 | h2
    · linarith
    · exact absurd h2 (by linarith)

/-! ## Survivors between two times -/

section Survivors

variable {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)

/-- The point of the slice `𝒳_i` of a space-time point `w` of time `i`. -/
def thm1560SliceOf (w : F.SpaceTime) {i : I} (h : w.time = i) : F.Slice i :=
  cast (congrArg F.Slice h) w.point

theorem thm1560_mk_sliceOf (w : F.SpaceTime) {i : I} (h : w.time = i) :
    (⟨i, thm1560SliceOf F w h⟩ : F.SpaceTime) = w := by
  obtain ⟨wt, wp⟩ := w
  subst h
  rfl

variable {F} in
theorem thm1560_point_eq_of_mk_eq {i : I} {p q : F.Slice i}
    (h : (⟨i, p⟩ : F.SpaceTime) = ⟨i, q⟩) : p = q :=
  eq_of_heq (SpaceTime.mk.inj h).2

/-- **The points of `ℛ_{σ₁}` that survive until `σ₂`.** `thm1560Survivors z τ s' hs` is
`thm1560Surv hs (s' - τ)`. -/
def thm1560Surv {σ₁ : ℝ} (h₁ : σ₁ ∈ I) (σ₂ : ℝ) : Set (F.Slice ⟨σ₁, h₁⟩) :=
  {y | ∃ hy : (⟨⟨σ₁, h₁⟩, y⟩ : F.SpaceTime) ∈ F.regularPart,
    σ₂ ∈ (thm1560Spacetime F hI hIn hcompat).survivalTimes ⟨_, hy⟩}

/-- The regular point of a survivor. -/
def thm1560SurvReg {σ₁ : ℝ} {h₁ : σ₁ ∈ I} {σ₂ : ℝ}
    (y : thm1560Surv F hI hIn hcompat h₁ σ₂) : F.regularPart :=
  ⟨⟨⟨σ₁, h₁⟩, y.1⟩, Exists.fst y.2⟩

theorem thm1560_survReg_mem {σ₁ : ℝ} {h₁ : σ₁ ∈ I} {σ₂ : ℝ}
    (y : thm1560Surv F hI hIn hcompat h₁ σ₂) :
    σ₂ ∈ (thm1560Spacetime F hI hIn hcompat).survivalTimes (thm1560SurvReg F hI hIn hcompat y) :=
  Exists.snd y.2

variable {F hI hIn hcompat} in
theorem thm1560_survReg_inj {σ₁ : ℝ} {h₁ : σ₁ ∈ I} {σ₂ : ℝ}
    {y y' : thm1560Surv F hI hIn hcompat h₁ σ₂}
    (h : thm1560SurvReg F hI hIn hcompat y = thm1560SurvReg F hI hIn hcompat y') : y = y' :=
  Subtype.ext (thm1560_point_eq_of_mk_eq (congrArg Subtype.val h))

/-- **The survival map `y ↦ y(σ₂)`** from the survivors of `ℛ_{σ₁}` until `σ₂` to the survivors
of `ℛ_{σ₂}` until `σ₁`. -/
def thm1560SurvMap {σ₁ σ₂ : ℝ} (h₁ : σ₁ ∈ I) (h₂ : σ₂ ∈ I)
    (y : thm1560Surv F hI hIn hcompat h₁ σ₂) : thm1560Surv F hI hIn hcompat h₂ σ₁ :=
  ⟨thm1560SliceOf F (((thm1560Spacetime F hI hIn hcompat).survivalPoint
      (thm1560SurvReg F hI hIn hcompat y) σ₂ : F.regularPart) : F.SpaceTime)
      (i := ⟨σ₂, h₂⟩)
      (Subtype.ext ((thm1560Spacetime F hI hIn hcompat).time_survivalPoint
        (thm1560_survReg_mem F hI hIn hcompat y))), by
    set 𝓢 := thm1560Spacetime F hI hIn hcompat
    set w := 𝓢.survivalPoint (thm1560SurvReg F hI hIn hcompat y) σ₂
    have hmk := thm1560_mk_sliceOf F (w : F.SpaceTime) (i := ⟨σ₂, h₂⟩)
      (Subtype.ext (𝓢.time_survivalPoint (thm1560_survReg_mem F hI hIn hcompat y)))
    have hmem : (⟨⟨σ₂, h₂⟩, thm1560SliceOf F (w : F.SpaceTime) (i := ⟨σ₂, h₂⟩)
        (Subtype.ext (𝓢.time_survivalPoint (thm1560_survReg_mem F hI hIn hcompat y)))⟩ :
        F.SpaceTime) ∈ F.regularPart := by
      rw [hmk]
      exact w.2
    refine ⟨hmem, ?_⟩
    have hw : (⟨_, hmem⟩ : F.regularPart) = w := Subtype.ext hmk
    rw [hw]
    exact (thm1560_survivesTo_symm (RicciFlow.Geometry.RicciFlowSpacetime.survivesTo_survivalPoint
      (thm1560_survReg_mem F hI hIn hcompat y))).mem_survivalTimes⟩

theorem thm1560_survReg_survMap {σ₁ σ₂ : ℝ} (h₁ : σ₁ ∈ I) (h₂ : σ₂ ∈ I)
    (y : thm1560Surv F hI hIn hcompat h₁ σ₂) :
    thm1560SurvReg F hI hIn hcompat (thm1560SurvMap F hI hIn hcompat h₁ h₂ y) =
      (thm1560Spacetime F hI hIn hcompat).survivalPoint (thm1560SurvReg F hI hIn hcompat y) σ₂ :=
  Subtype.ext (thm1560_mk_sliceOf F _ (Subtype.ext
    ((thm1560Spacetime F hI hIn hcompat).time_survivalPoint
      (thm1560_survReg_mem F hI hIn hcompat y))))

theorem thm1560_survMap_survMap {σ₁ σ₂ : ℝ} (h₁ : σ₁ ∈ I) (h₂ : σ₂ ∈ I)
    (y : thm1560Surv F hI hIn hcompat h₁ σ₂) :
    thm1560SurvMap F hI hIn hcompat h₂ h₁ (thm1560SurvMap F hI hIn hcompat h₁ h₂ y) = y := by
  apply thm1560_survReg_inj
  rw [thm1560_survReg_survMap, thm1560_survReg_survMap]
  exact (thm1560_survivesTo_symm (RicciFlow.Geometry.RicciFlowSpacetime.survivesTo_survivalPoint
    (thm1560_survReg_mem F hI hIn hcompat y))).survivalPoint_eq

/-- **The survival map is a bijection** `S₁ ≃ S₂` (inverse: survival back to `σ₁`). -/
def thm1560SurvEquiv {σ₁ σ₂ : ℝ} (h₁ : σ₁ ∈ I) (h₂ : σ₂ ∈ I) :
    thm1560Surv F hI hIn hcompat h₁ σ₂ ≃ thm1560Surv F hI hIn hcompat h₂ σ₁ where
  toFun := thm1560SurvMap F hI hIn hcompat h₁ h₂
  invFun := thm1560SurvMap F hI hIn hcompat h₂ h₁
  left_inv := thm1560_survMap_survMap F hI hIn hcompat h₁ h₂
  right_inv := thm1560_survMap_survMap F hI hIn hcompat h₂ h₁

end Survivors

/-! ## The flow-box chart through a survivor -/

section Chart

variable {I : Set ℝ} {F : MetricFlow.{u} I} (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)

/-- **A regular chart along the worldlines through a regular point** (the flow-box chart
`RegularChart.flowBox`, Bamler II, Theorem 9.12): if `y ∈ ℛ` survives until times `lo` and `hi`
with `(lo, hi) ⊆ I`, there is a regular chart with times `(lo, hi)` whose lines
`r ↦ c(q, r)` are the worldlines `r ↦ (base q)(r)` through points `base q` of time `𝔱(y)`, one of
which is `y`. -/
theorem thm1560_exists_flowBox (y : F.regularPart) {lo hi : ℝ} (hJI : Ioo lo hi ⊆ I)
    (hloy : lo ∈ (thm1560Spacetime F hI hIn hcompat).survivalTimes y)
    (hhiy : hi ∈ (thm1560Spacetime F hI hIn hcompat).survivalTimes y) :
    ∃ (c : F.RegularChart) (base : c.Carrier → F.regularPart), c.times = Ioo lo hi ∧
      (∀ q, ((base q : F.SpaceTime).time : ℝ) = ((y : F.SpaceTime).time : ℝ)) ∧
      (∀ q, Ioo lo hi ⊆ (thm1560Spacetime F hI hIn hcompat).survivalTimes (base q)) ∧
      (∀ q r (hr : r ∈ c.times), c.toSpaceTime (q, ⟨r, hr⟩) =
        ((thm1560Spacetime F hI hIn hcompat).survivalPoint (base q) r : F.SpaceTime)) ∧
      ∃ q, base q = y := by
  set 𝓢 := thm1560Spacetime F hI hIn hcompat with h𝓢
  set σ : ℝ := ((y : F.SpaceTime).time : ℝ) with hσ
  obtain ⟨n, z₀, hz₀⟩ := SliceManifold.exists_val_eq y
  let ι : SliceManifold F σ n → 𝓢.slice σ := fun z => ⟨(z : F.regularPart), z.time_val⟩
  have hι : Continuous ι := SliceManifold.isEmbedding_val.continuous.subtype_mk _
  let U : Set (SliceManifold F σ n) :=
    ι ⁻¹' ({w : 𝓢.slice σ | lo ∈ 𝓢.survivalTimes w} ∩ {w | hi ∈ 𝓢.survivalTimes w})
  have hU : IsOpen U := ((RicciFlow.Geometry.RicciFlowSpacetime.isOpen_setOf_mem_survivalTimes
    (𝓢 := 𝓢) σ lo).inter (RicciFlow.Geometry.RicciFlowSpacetime.isOpen_setOf_mem_survivalTimes
    (𝓢 := 𝓢) σ hi)).preimage hι
  let S : TopologicalSpace.Opens (SliceManifold F σ n) := ⟨U, hU⟩
  have hsurv : ∀ z ∈ S, Ioo lo hi ⊆ 𝓢.survivalTimes (z : F.regularPart) := fun z hz r hr =>
    (𝓢.ordConnected_survivalTimes _).out hz.1 hz.2 ⟨hr.1.le, hr.2.le⟩
  have hJ : ∀ r ∈ Ioo lo hi, Ioo lo hi ∈ 𝓝[I] r := fun r hr =>
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hr.1 hr.2)
  refine ⟨RegularChart.flowBox hI hIn hcompat S ordConnected_Ioo hJI hJ hsurv,
    fun (q : S) => ((q : SliceManifold F σ n) : F.regularPart), rfl,
    fun (q : S) => (q : SliceManifold F σ n).time_val, fun (q : S) => hsurv _ q.2,
    fun (q : S) r hr => SliceManifold.mk_flowBoxSlice hI hIn hcompat S r (hJI hr) _ q,
    ⟨⟨z₀, ?_⟩, hz₀⟩⟩
  change lo ∈ 𝓢.survivalTimes (z₀ : F.regularPart) ∧ hi ∈ 𝓢.survivalTimes (z₀ : F.regularPart)
  rw [hz₀]
  exact ⟨hloy, hhiy⟩

end Chart

/-! ## Ricci-flat charts are static -/

/-- **`Ric = 0` makes the chart metric constant** (`∂_t g = -2 Ric = 0`): for a regular chart
with open interval of times all of whose points lie in `ℛ_{(a,0)}`, where `Ric = 0`
(`Thm1560RicciFlatOn`), the metrics at any two chart times agree. -/
theorem thm1560_metric_eq_of_ricciFlat {I : Set ℝ} {F : MetricFlow.{u} I} {a : ℝ}
    (hRic : Thm1560RicciFlatOn F (thm1550Reg F a)) (c : F.RegularChart) {lo hi : ℝ}
    (hct : c.times = Ioo lo hi)
    (hreg : ∀ r (hr : r ∈ c.times) (p : c.Carrier), c.toSpaceTime (p, ⟨r, hr⟩) ∈ thm1550Reg F a)
    {s₁ s₂ : ℝ} (h₁ : s₁ ∈ c.times) (h₂ : s₂ ∈ c.times) : c.metric s₁ = c.metric s₂ := by
  apply SmoothRiemannianMetric.ext_inner
  intro p v w
  have hd : ∀ r ∈ Ioo lo hi, HasDerivAt (fun r => (c.metric r).inner p v w) 0 r := by
    intro r hr
    have hr' : r ∈ c.times := hct ▸ hr
    have h := (c.isRicciFlowOn.equation r hr' p v w).hasDerivAt
      (by rw [hct]; exact Ioo_mem_nhds hr.1 hr.2)
    have hR := hRic c r hr' p (hreg r hr' p)
    rw [← DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor, hR] at h
    refine h.congr_deriv ?_
    change -2 * (0 : ℝ) = 0
    ring
  exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo lo hi).isPreconnected
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt) (fun r hr => (hd r hr).deriv)
    (hct ▸ h₁) (hct ▸ h₂)

/-! ## The kernel identity along worldlines -/

/-- **`K(x(t); w(𝔱(w) + t - 𝔱(x))) = K(x; w)`** (Bamler III, l.5515–5517 and `eq_partial_tf_f_0`,
from `eq_K_dt_invariant`): along the two worldlines the time gap is constant and
`β ↦ K(x(𝔱(x) + β); w(𝔱(w) + β))` has zero derivative (`thm1560_hasDerivAt_kernel_diag`,
from `Thm1560KernelIdentity`), so it is constant. Either sign of `t - 𝔱(x)` is allowed. -/
theorem thm1560_kernel_survivalPoint_eq {I : Set ℝ} {F : MetricFlow.{u} I} (hI0 : I = Iic 0)
    (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    {a : ℝ} (hK : Thm1560KernelIdentity F a) (x w : F.regularPart) {t σ' : ℝ}
    (hvu : ((w : F.SpaceTime).time : ℝ) < (x : F.SpaceTime).time)
    (ht : t ∈ (thm1560Spacetime F hI hIn hcompat).survivalTimes x)
    (hσ' : σ' = ((w : F.SpaceTime).time : ℝ) + (t - (x : F.SpaceTime).time))
    (hw : σ' ∈ (thm1560Spacetime F hI hIn hcompat).survivalTimes w)
    (hav : a < (w : F.SpaceTime).time) (haσ : a < σ')
    (hu0 : ((x : F.SpaceTime).time : ℝ) < 0) (ht0 : t < 0) :
    F.regularPartHeatKernel ((thm1560Spacetime F hI hIn hcompat).survivalPoint x t : F.SpaceTime)
        ((thm1560Spacetime F hI hIn hcompat).survivalPoint w σ' : F.SpaceTime) =
      F.regularPartHeatKernel x w := by
  set 𝓢 := thm1560Spacetime F hI hIn hcompat with h𝓢
  set u : ℝ := ((x : F.SpaceTime).time : ℝ) with hu
  set v : ℝ := ((w : F.SpaceTime).time : ℝ) with hv
  set b : ℝ := t - u with hb
  have hmem : ∀ s : ℝ, s ≤ 0 → s ∈ I := fun s h => by rw [hI0]; exact h
  have hIl : ∀ t ∈ I, ∃ s ∈ I, s < t := fun t ht => by
    rw [hI0] at ht
    exact ⟨t - 1, hmem _ (by linarith [mem_Iic.1 ht]), by linarith⟩
  have hnhds : ∀ s : ℝ, s < 0 → I ∈ 𝓝 s := fun s h => by rw [hI0]; exact Iic_mem_nhds h
  have hβ : ∀ β ∈ uIcc 0 b, (0 ≤ β ∧ β ≤ b) ∨ (b ≤ β ∧ β ≤ 0) := fun β h => by
    rcases le_total 0 b with h' | h'
    · rw [uIcc_of_le h'] at h
      exact Or.inl h
    · rw [uIcc_of_ge h'] at h
      exact Or.inr h
  have hxs : ∀ β ∈ uIcc 0 b, u + β ∈ 𝓢.survivalTimes x := fun β h => by
    have hm : u + β ∈ uIcc u t := by
      rcases hβ β h with h | h
      · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
      · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
    exact (𝓢.ordConnected_survivalTimes x).uIcc_subset (𝓢.time_mem_survivalTimes x) ht hm
  have hys : ∀ β ∈ uIcc 0 b, v + β ∈ 𝓢.survivalTimes w := fun β h => by
    have hm : v + β ∈ uIcc v σ' := by
      rcases hβ β h with h | h
      · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
      · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
    exact (𝓢.ordConnected_survivalTimes w).uIcc_subset (𝓢.time_mem_survivalTimes w) hw hm
  set f : ℝ → ℝ := fun β => F.regularPartHeatKernel (𝓢.survivalPoint x (u + β) : F.SpaceTime)
    (𝓢.survivalPoint w (v + β) : F.SpaceTime) with hf
  -- continuity on the segment
  have hXc : ContinuousOn (fun β => (𝓢.survivalPoint x (u + β) : F.SpaceTime)) (uIcc 0 b) := by
    have hw' := (RicciFlow.Geometry.RicciFlowSpacetime.isWorldlineOn_survivalPoint_survivalTimes
      (𝓢 := 𝓢) x).continuousOn
    exact continuous_subtype_val.comp_continuousOn
      (hw'.comp (continuous_const.add continuous_id).continuousOn fun β hβ => hxs β hβ)
  have hYc : ContinuousOn (fun β => (𝓢.survivalPoint w (v + β) : F.SpaceTime)) (uIcc 0 b) := by
    have hw' := (RicciFlow.Geometry.RicciFlowSpacetime.isWorldlineOn_survivalPoint_survivalTimes
      (𝓢 := 𝓢) w).continuousOn
    exact continuous_subtype_val.comp_continuousOn
      (hw'.comp (continuous_const.add continuous_id).continuousOn fun β hβ => hys β hβ)
  have hKc : ∀ β ∈ uIcc 0 b, ContinuousAt
      (fun z : F.SpaceTime × F.SpaceTime => F.regularPartHeatKernel z.1 z.2)
      ((𝓢.survivalPoint x (u + β) : F.SpaceTime), (𝓢.survivalPoint w (v + β) : F.SpaceTime)) := by
    intro β hβ'
    have htx : 𝓢.time (𝓢.survivalPoint x (u + β)) = u + β := 𝓢.time_survivalPoint (hxs β hβ')
    have hty : 𝓢.time (𝓢.survivalPoint w (v + β)) = v + β := 𝓢.time_survivalPoint (hys β hβ')
    have hlt' : (((𝓢.survivalPoint w (v + β) : F.regularPart) : F.SpaceTime).time : ℝ) <
        ((𝓢.survivalPoint x (u + β) : F.SpaceTime).time : ℝ) := by
      change 𝓢.time _ < 𝓢.time _
      rw [htx, hty]
      linarith
    obtain ⟨φ', hφt, hφr⟩ := (𝓢.survivalPoint w (v + β)).2
    rcases Nat.eq_zero_or_pos φ'.dim with h0 | hpos
    · exact continuousAt_regularPartHeatKernel_of_dim_eq_zero hI hIl ⟨φ', h0, hφt, hφr⟩ hlt'
    · exact continuousAt_regularPartHeatKernel hI hIl hpos ⟨φ', rfl, hφt, hφr⟩ hlt'
  have hcont : ContinuousOn f (uIcc 0 b) := fun β hβ' =>
    (hKc β hβ').comp_continuousWithinAt (f := fun β' =>
      ((𝓢.survivalPoint x (u + β') : F.SpaceTime), (𝓢.survivalPoint w (v + β') : F.SpaceTime)))
      ((hXc β hβ').prodMk (hYc β hβ'))
  -- vanishing derivative strictly between `0` and `b`
  have hderiv : ∀ β ∈ Ioo (min 0 b) (max 0 b), HasDerivAt f 0 β := by
    intro β hβ'
    have hβu : β ∈ uIcc 0 b := by
      rcases le_total 0 b with h' | h'
      · rw [min_eq_left h', max_eq_right h'] at hβ'
        rw [uIcc_of_le h']
        exact Ioo_subset_Icc_self hβ'
      · rw [min_eq_right h', max_eq_left h'] at hβ'
        rw [uIcc_of_ge h']
        exact Ioo_subset_Icc_self hβ'
    have hσb : σ' = v + b := by rw [hσ']
    have hav' : a < v + β := by
      rcases hβ β hβu with h | h <;> linarith
    have hu0' : u + β < 0 := by
      rcases hβ β hβu with h | h <;> linarith
    exact thm1560_hasDerivAt_kernel_diag hI hIn hIl hcompat hK x w (u := u) (v := v) (β₀ := β)
      (hxs β hβu) (hys β hβu) hvu hav' hu0' (hmem 0 le_rfl) (hnhds _ hu0')
      (hnhds _ (by linarith))
  have key : f b = f 0 := thm1560_eq_of_hasDerivAt_zero hcont hderiv
  have e1 : u + b = t := by rw [hb]; ring
  have e2 : v + b = σ' := by rw [hσ']
  have hx₀ : 𝓢.survivalPoint x u = x := 𝓢.survivalPoint_time x
  have hw₀ : 𝓢.survivalPoint w v = w := 𝓢.survivalPoint_time w
  calc F.regularPartHeatKernel (𝓢.survivalPoint x t : F.SpaceTime)
        (𝓢.survivalPoint w σ' : F.SpaceTime) = f b := by simp only [hf, e1, e2]
    _ = f 0 := key
    _ = _ := by simp only [hf, add_zero, hx₀, hw₀]

/-! ## The headline -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The survival map transports the kernel on survivors** (`Thm1560SurvivorTransportStatement`;
Bamler III, arXiv:2009.03243v2, proof of Claim 15.65, `eq_partial_tf_f_0` and the Fubini step,
l.5530–5541). The survival map `Φ : S₁ → S₂`, `y ↦ y(𝔱(x') - τ)`, is a bijection
(`thm1560SurvEquiv`). Near every survivor, a flow-box chart `c` (`thm1560_exists_flowBox`) over a
time interval containing both base times, inside `(a, 0)`, has `Φ (c(p, s₁)) = c(p, s₂)`; its
metric is static (`Ric = 0`, `thm1560_metric_eq_of_ricciFlat`) and
`K(x'; c(p, s₂)) = K(x; c(p, s₁))` (`thm1560_kernel_survivalPoint_eq`), so, by
`ν = K dg` on `ℛ_s` (`comap_kernel_eq_withDensity_regularPartHeatKernel`, Bamler II, Theorem
9.12(f)), `c_{s₁}^* ν_{x;s₁} = c_{s₂}^* ν_{x';s₂}`. Countably many such charts cover `S₁`
(Lindelöf), and `integral_subtype_eq_of_chart_cover` transports the integrals. -/
theorem thm1560SurvivorTransport {n Δ : ℕ} : Thm1560SurvivorTransportStatement.{u} E n Δ := by
  intro _ hn _ hL hCS h3 Y Z hlim hB φ R C hZ a M hlt hSet hRic hK hI hIn hcompat x τ t hτ ht
    hxa hta hx0 ht0 x' g hs hs'
  set 𝓢 := thm1560Spacetime R.flow hI hIn hcompat with h𝓢
  have hI0 : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ s : ℝ, s ≤ 0 → s ∈ R.times := fun s h => by rw [hI0]; exact h
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht => by
    rw [hI0] at ht
    exact ⟨t - 1, hmem _ (by linarith [mem_Iic.1 ht]), by linarith⟩
  have hnhds : ∀ s : ℝ, s < 0 → R.times ∈ 𝓝 s := fun s h => by rw [hI0]; exact Iic_mem_nhds h
  have hx't : ((x' : R.flow.SpaceTime).time : ℝ) = t := 𝓢.time_survivalPoint ht
  set s₁ : ℝ := ((x : R.flow.SpaceTime).time : ℝ) - τ with hs₁
  set s₂ : ℝ := ((x' : R.flow.SpaceTime).time : ℝ) - τ with hs₂
  have hs₂t : s₂ = t - τ := by rw [hs₂, hx't]
  have hs₁0 : s₁ < 0 := by rw [hs₁]; linarith
  have hs₂0 : s₂ < 0 := by rw [hs₂t]; linarith
  have has₁ : a < s₁ := hxa
  have has₂ : a < s₂ := by rw [hs₂t]; exact hta
  have hS₁ : thm1560Survivors R.flow hI hIn hcompat x τ t hs =
      thm1560Surv R.flow hI hIn hcompat hs s₂ := by
    simp only [thm1560Survivors, thm1560Surv, hs₂t]
    rfl
  rw [hS₁]
  change _ = ∫ y in thm1560Surv R.flow hI hIn hcompat hs' s₁,
    g (R.flow.regularPartHeatKernel x' ⟨⟨_, hs'⟩, y⟩) ∂thm1560NashMeasure R.flow x' hτ hs'
  set S₁ := thm1560Surv R.flow hI hIn hcompat hs s₂ with hS₁def
  set S₂ := thm1560Surv R.flow hI hIn hcompat hs' s₁ with hS₂def
  set e := thm1560SurvEquiv R.flow hI hIn hcompat hs hs' with he
  set ν₁ := thm1560NashMeasure R.flow x hτ hs with hν₁
  set ν₂ := thm1560NashMeasure R.flow x' hτ hs' with hν₂
  -- the kernel identity along worldlines
  have hP : ∀ w : R.flow.regularPart, ((w : R.flow.SpaceTime).time : ℝ) = s₁ →
      s₂ ∈ 𝓢.survivalTimes w →
      R.flow.regularPartHeatKernel (x' : R.flow.SpaceTime) (𝓢.survivalPoint w s₂ :
        R.flow.SpaceTime) = R.flow.regularPartHeatKernel x w := fun w hw1 hw2 =>
    thm1560_kernel_survivalPoint_eq hI0 hI hIn hcompat hK x w (by rw [hw1, hs₁]; linarith) ht
      (by rw [hw1, hs₂t, hs₁]; ring) hw2 (by rw [hw1]; exact has₁) has₂ hx0 ht0
  -- a chart near every survivor
  have hch : ∀ y : S₁, ∃ (c : R.flow.RegularChart) (h₁ : s₁ ∈ c.openTimes)
      (h₂ : s₂ ∈ c.openTimes), (y : R.flow.Slice ⟨s₁, hs⟩) ∈ range (c.slice ⟨s₁, h₁.1⟩) ∧
      (∀ p, c.slice ⟨s₁, h₁.1⟩ p ∈ S₁) ∧
      (∀ p (hp : c.slice ⟨s₁, h₁.1⟩ p ∈ S₁),
        ((e ⟨_, hp⟩ : S₂) : R.flow.Slice ⟨s₂, hs'⟩) = c.slice ⟨s₂, h₂.1⟩ p) ∧
      Measure.comap (c.slice ⟨s₁, h₁.1⟩) ν₁ = Measure.comap (c.slice ⟨s₂, h₂.1⟩) ν₂ := by
    intro y
    set w := thm1560SurvReg R.flow hI hIn hcompat y with hwdef
    have hw2 : s₂ ∈ 𝓢.survivalTimes w := thm1560_survReg_mem R.flow hI hIn hcompat y
    have hw1 : s₁ ∈ 𝓢.survivalTimes w := 𝓢.time_mem_survivalTimes w
    have hm : min s₁ s₂ ∈ 𝓢.survivalTimes w := by
      rcases min_choice s₁ s₂ with h | h <;> rw [h] <;> assumption
    have hM : max s₁ s₂ ∈ 𝓢.survivalTimes w := by
      rcases max_choice s₁ s₂ with h | h <;> rw [h] <;> assumption
    have hm0 : min s₁ s₂ < 0 := lt_of_le_of_lt (min_le_left _ _) hs₁0
    have hM0 : max s₁ s₂ < 0 := max_lt hs₁0 hs₂0
    have hNm : 𝓢.survivalTimes w ∈ 𝓝 (min s₁ s₂) := by
      have h := thm1560_survivalTimes_mem_nhdsWithin hm
      rwa [nhdsWithin_eq_nhds.2 (hnhds _ hm0)] at h
    have hNM : 𝓢.survivalTimes w ∈ 𝓝 (max s₁ s₂) := by
      have h := thm1560_survivalTimes_mem_nhdsWithin hM
      rwa [nhdsWithin_eq_nhds.2 (hnhds _ hM0)] at h
    obtain ⟨ε, hε, hεb⟩ := Metric.mem_nhds_iff.1
      (inter_mem hNm (Ioi_mem_nhds (lt_min has₁ has₂)))
    obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.1 (inter_mem hNM (Iio_mem_nhds hM0))
    have hlo := hεb (show min s₁ s₂ - ε / 2 ∈ Metric.ball (min s₁ s₂) ε by
      rw [Real.ball_eq_Ioo]; constructor <;> linarith)
    have hhi := hδb (show max s₁ s₂ + δ / 2 ∈ Metric.ball (max s₁ s₂) δ by
      rw [Real.ball_eq_Ioo]; constructor <;> linarith)
    set lo := min s₁ s₂ - ε / 2 with hlodef
    set hi := max s₁ s₂ + δ / 2 with hhidef
    have hlo1 : lo < s₁ := by linarith [min_le_left s₁ s₂]
    have hlo2 : lo < s₂ := by linarith [min_le_right s₁ s₂]
    have hhi1 : s₁ < hi := by linarith [le_max_left s₁ s₂]
    have hhi2 : s₂ < hi := by linarith [le_max_right s₁ s₂]
    have hhi0 : hi < 0 := hhi.2
    have halo : a < lo := hlo.2
    have hJI : Ioo lo hi ⊆ R.times := fun r hr => hmem r (by linarith [hr.2])
    obtain ⟨c, base, hct, hbt, hbs, hcs, q₀, hq₀⟩ :=
      thm1560_exists_flowBox hI hIn hcompat w hJI hlo.1 hhi.1
    have hJ₁ : s₁ ∈ Ioo lo hi := ⟨hlo1, hhi1⟩
    have hJ₂ : s₂ ∈ Ioo lo hi := ⟨hlo2, hhi2⟩
    have hopen : ∀ r ∈ Ioo lo hi, r ∈ c.openTimes := fun r hr =>
      ⟨hct ▸ hr, by rw [hct]; exact mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hr.1 hr.2)⟩
    have hbase : ∀ q, c.toSpaceTime (q, ⟨s₁, (hopen s₁ hJ₁).1⟩) =
        (base q : R.flow.SpaceTime) := by
      intro q
      rw [hcs]
      have h := 𝓢.survivalPoint_time (base q)
      have ht' : 𝓢.time (base q) = s₁ := hbt q
      rw [ht'] at h
      rw [h]
    have hreg : ∀ r (hr : r ∈ c.times) (p : c.Carrier),
        c.toSpaceTime (p, ⟨r, hr⟩) ∈ thm1550Reg R.flow a := by
      intro r hr p
      have hr' : r ∈ Ioo lo hi := hct ▸ hr
      have htr : 𝓢.time (𝓢.survivalPoint (base p) r) = r := 𝓢.time_survivalPoint (hbs p hr')
      rw [hcs]
      refine ⟨(𝓢.survivalPoint (base p) r).2, ?_, ?_⟩
      · change a < 𝓢.time (𝓢.survivalPoint (base p) r)
        rw [htr]
        linarith [hr'.1]
      · change 𝓢.time (𝓢.survivalPoint (base p) r) < 0
        rw [htr]
        linarith [hr'.2]
    have hmemp : ∀ p, c.slice ⟨s₁, (hopen s₁ hJ₁).1⟩ p ∈ S₁ := by
      intro p
      have hmp : (⟨⟨s₁, hs⟩, c.slice ⟨s₁, (hopen s₁ hJ₁).1⟩ p⟩ : R.flow.SpaceTime) ∈
          R.flow.regularPart := by
        have h := hbase p
        change (⟨⟨s₁, hs⟩, c.slice ⟨s₁, (hopen s₁ hJ₁).1⟩ p⟩ : R.flow.SpaceTime) = _ at h
        rw [h]
        exact (base p).2
      refine ⟨hmp, ?_⟩
      have hb : (⟨_, hmp⟩ : R.flow.regularPart) = base p := Subtype.ext (hbase p)
      rw [hb]
      exact hbs p hJ₂
    refine ⟨c, hopen s₁ hJ₁, hopen s₂ hJ₂, ⟨q₀, ?_⟩, hmemp, ?_, ?_⟩
    · exact thm1560_point_eq_of_mk_eq ((hbase q₀).trans (congrArg Subtype.val hq₀))
    · intro p hp
      apply thm1560_point_eq_of_mk_eq (i := ⟨s₂, hs'⟩)
      have h1 := congrArg Subtype.val
        (thm1560_survReg_survMap R.flow hI hIn hcompat hs hs' ⟨_, hp⟩)
      have h2 : thm1560SurvReg R.flow hI hIn hcompat ⟨_, hp⟩ = base p := Subtype.ext (hbase p)
      rw [h2, ← hcs p s₂ (hopen s₂ hJ₂).1] at h1
      exact h1
    · have hsx₁ : s₁ < ((x : R.flow.SpaceTime).time : ℝ) := by rw [hs₁]; linarith
      have hsx₂ : s₂ < ((x' : R.flow.SpaceTime).time : ℝ) := by rw [hs₂]; linarith
      have e1 := comap_kernel_eq_withDensity_regularPartHeatKernel hI hIl c
        (x : R.flow.SpaceTime) (hopen s₁ hJ₁) hsx₁
      have e2 := comap_kernel_eq_withDensity_regularPartHeatKernel hI hIl c
        (x' : R.flow.SpaceTime) (hopen s₂ hJ₂) hsx₂
      refine e1.trans (Eq.trans ?_ e2.symm)
      rw [thm1560_metric_eq_of_ricciFlat hRic c hct hreg (hopen s₁ hJ₁).1 (hopen s₂ hJ₂).1]
      congr 1
      funext p
      rw [hbase p, hcs p s₂ (hopen s₂ hJ₂).1, hP (base p) (hbt p) (hbs p hJ₂)]
  choose c h₁ h₂ hrange hmemS hrel hcomap using hch
  have hacc₁ : IsLeftAccumulationTime R.times s₁ := isLeftAccumulationTime_of_leftOpen hI hIl hs
  have hacc₂ : IsLeftAccumulationTime R.times s₂ :=
    isLeftAccumulationTime_of_leftOpen hI hIl hs'
  let O : S₁ → Set (R.flow.Slice ⟨s₁, hs⟩) := fun y => range ((c y).slice ⟨s₁, (h₁ y).1⟩)
  have hO : ∀ y, IsOpen (O y) := fun y =>
    ((c y).isOpenEmbedding_slice_of_leftAccumulation ⟨s₁, (h₁ y).1⟩ hacc₁).isOpen_range
  let O₂ : S₁ → Set (R.flow.Slice ⟨s₂, hs'⟩) := fun y => range ((c y).slice ⟨s₂, (h₂ y).1⟩)
  have hO₂ : ∀ y, IsOpen (O₂ y) := fun y =>
    ((c y).isOpenEmbedding_slice_of_leftAccumulation ⟨s₂, (h₂ y).1⟩ hacc₂).isOpen_range
  have hS₁eq : S₁ = ⋃ y, O y := by
    ext z
    constructor
    · intro hz
      exact mem_iUnion.2 ⟨⟨z, hz⟩, hrange ⟨z, hz⟩⟩
    · intro hz
      obtain ⟨y, p, rfl⟩ := mem_iUnion.1 hz
      exact hmemS y p
  have hS₂eq : S₂ = ⋃ y, O₂ y := by
    ext z
    constructor
    · intro hz
      set y := e.symm ⟨z, hz⟩ with hy
      obtain ⟨p, hp⟩ := hrange y
      have hpy : (⟨_, hmemS y p⟩ : S₁) = y := Subtype.ext hp
      have hey : e ⟨_, hmemS y p⟩ = ⟨z, hz⟩ := by
        rw [hpy, hy]
        exact e.apply_symm_apply _
      have h := hrel y p (hmemS y p)
      rw [hey] at h
      exact mem_iUnion.2 ⟨y, p, h.symm⟩
    · intro hz
      obtain ⟨y, p, rfl⟩ := mem_iUnion.1 hz
      have h := (e ⟨_, hmemS y p⟩).2
      rwa [hrel y p (hmemS y p)] at h
  have hX : MeasurableSet S₁ := by
    rw [hS₁eq]
    exact (isOpen_iUnion hO).measurableSet
  have hY : MeasurableSet S₂ := by
    rw [hS₂eq]
    exact (isOpen_iUnion hO₂).measurableSet
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable O hO
  have : Countable T := hTc.to_subtype
  have hcov : ∀ z : S₁, ∃ (i : T) (p : (c i).Carrier),
      (c i).slice ⟨s₁, (h₁ i).1⟩ p = (z : R.flow.Slice ⟨s₁, hs⟩) := by
    intro z
    have hz : (z : R.flow.Slice ⟨s₁, hs⟩) ∈ ⋃ i ∈ T, O i := by
      rw [hTU]
      exact mem_iUnion.2 ⟨z, hrange z⟩
    obtain ⟨i, hiT, p, hp⟩ := mem_iUnion₂.1 hz
    exact ⟨⟨i, hiT⟩, p, hp⟩
  have key := integral_subtype_eq_of_chart_cover hX hY e (ι := T)
    (C := fun i => (c i).Carrier) (fun i => (c i).slice ⟨s₁, (h₁ i).1⟩)
    (fun i => (c i).slice ⟨s₂, (h₂ i).1⟩)
    (fun i => (c i).measurableEmbedding_slice_of_sigmaCompact (h₁ i).1)
    (fun i => (c i).measurableEmbedding_slice_of_sigmaCompact (h₂ i).1) hcov
    (fun i p hp => hrel i p hp) ν₁ ν₂ (fun i => hcomap i)
    (fun z => g (R.flow.regularPartHeatKernel x' ⟨⟨_, hs'⟩, z.1⟩))
  rw [← integral_subtype_comap hX (fun y => g (R.flow.regularPartHeatKernel x ⟨⟨_, hs⟩, y⟩)),
    ← integral_subtype_comap hY (fun y => g (R.flow.regularPartHeatKernel x' ⟨⟨_, hs'⟩, y⟩))]
  refine Eq.trans ?_ key
  congr 1
  funext y
  congr 1
  have h1 := congrArg Subtype.val (thm1560_survReg_survMap R.flow hI hIn hcompat hs hs' y)
  change (⟨⟨s₂, hs'⟩, (e y : R.flow.Slice ⟨s₂, hs'⟩)⟩ : R.flow.SpaceTime) = _ at h1
  symm
  rw [h1]
  exact hP _ rfl (thm1560_survReg_mem R.flow hI hIn hcompat y)

end RicciFlow.Bamler.Structure
