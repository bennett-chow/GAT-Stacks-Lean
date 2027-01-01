/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.CompactOpen
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # Actual radial reparametrizations with possibly bounded image

A continuous strictly increasing scalar on the original nonnegative ray,
fixing zero, gives the actual radial map on any real normed model. No
unboundedness, finite dimension, nonzero vector, or inverse-continuity
hypothesis is supplied. Original open and closed ball images are exact.
Polar coordinates establish openness away from zero, and the original ball
images establish openness at zero.
-/

public section
noncomputable section

open Set Topology Filter Metric

namespace Smoothability.RadialReparametrization

variable (ρ : ℝ → ℝ) (hzero : ρ 0 = 0) (hmono : StrictMonoOn ρ (Ici 0))

include hzero hmono

theorem scalar_nonneg (s : ℝ) (hs : 0 ≤ s) : 0 ≤ ρ s := by
  have h := hmono.monotoneOn (show (0 : ℝ) ∈ Ici 0 from le_rfl) hs hs
  simpa only [hzero] using h

theorem scalar_pos (s : ℝ) (hs : 0 < s) : 0 < ρ s := by
  have h := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hs.le hs
  simpa only [hzero] using h

variable (hcont : ContinuousOn ρ (Ici 0))

include hcont

theorem scalar_image_Icc (a : ℝ) (ha : 0 ≤ a) :
    ρ '' Icc (0 : ℝ) a = Icc (0 : ℝ) (ρ a) := by
  simpa only [hzero] using
    (hcont.mono (show Icc (0 : ℝ) a ⊆ Ici 0 from fun _ hx => hx.1)).image_Icc_of_monotoneOn ha
      (hmono.monotoneOn.mono (fun _ hx => hx.1))

theorem scalar_image_Ico (a : ℝ) (ha : 0 ≤ a) :
    ρ '' Ico (0 : ℝ) a = Ico (0 : ℝ) (ρ a) := by
  simpa only [hzero] using
    (hcont.mono (show Icc (0 : ℝ) a ⊆ Ici 0 from fun _ hx => hx.1)).image_Ico_of_strictMonoOn ha
      (hmono.mono (fun _ hx => hx.1))

theorem scalar_image_Ioo (a : ℝ) (ha : 0 ≤ a) :
    ρ '' Ioo (0 : ℝ) a = Ioo (0 : ℝ) (ρ a) := by
  simpa only [hzero] using
    (hcont.mono (show Icc (0 : ℝ) a ⊆ Ici 0 from fun _ hx => hx.1)).image_Ioo_of_strictMonoOn ha
      (hmono.mono (fun _ hx => hx.1))

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The original radial formula, using total real division also at the origin. -/
@[expose] def map (x : E) : E := (ρ ‖x‖ / ‖x‖) • x

omit hzero hmono hcont in
@[simp] theorem map_zero : map ρ (0 : E) = 0 := by simp [map]

omit hcont in
/-- The original norm is exactly the prescribed scalar radius. -/
theorem norm_map (x : E) : ‖map ρ x‖ = ρ ‖x‖ := by
  by_cases hx : x = 0
  · simp only [hx, map_zero, norm_zero, hzero]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [map, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (scalar_nonneg ρ hzero hmono ‖x‖ (norm_nonneg x)),
    abs_of_nonneg (norm_nonneg x), div_mul_cancel₀ _ hn]

omit hcont in
/-- Injectivity follows from exact original norms and the actual positive
scalar multiplier; it does not use finite dimension or invariance of domain. -/
theorem injective_map : Function.Injective (map (E := E) ρ) := by
  intro x y hxy
  have hn : ‖x‖ = ‖y‖ := hmono.injOn (norm_nonneg x) (norm_nonneg y)
    (by simpa only [norm_map ρ hzero hmono] using congrArg norm hxy)
  by_cases hx : x = 0
  · subst x
    have hy : y = 0 := norm_eq_zero.mp (by simpa only [norm_zero] using hn.symm)
    exact hy.symm
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  apply smul_right_injective E
    (div_ne_zero (scalar_pos ρ hzero hmono ‖x‖ hxnorm).ne' hxnorm.ne')
  simpa only [map, ← hn] using hxy

/-- Original continuity, including at zero by the exact norm identity. -/
theorem continuous_map : Continuous (map (E := E) ρ) := by
  have hnorm : Continuous fun x : E => ρ ‖x‖ :=
    hcont.comp_continuous continuous_norm (fun x => norm_nonneg x)
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    change Tendsto (map (E := E) ρ) (𝓝 0) (𝓝 (map ρ 0))
    rw [map_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_map ρ hzero hmono, norm_zero, hzero] using
      (hnorm.tendsto (0 : E))
  · exact (hnorm.continuousAt.div continuous_norm.continuousAt
      (norm_ne_zero_iff.mpr hx)).smul continuous_id.continuousAt

omit hmono hcont in
/-- An actual scalar preimage supplies an actual vector preimage in the
original target direction, with its original norm retained exactly. -/
theorem exists_preimage_of_scalar_eq (s : ℝ) (hs : 0 ≤ s)
    (y : E) (hy : y ≠ 0) (hsy : ρ s = ‖y‖) :
    ∃ x : E, ‖x‖ = s ∧ map ρ x = y := by
  have hynorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hsne : s ≠ 0 := by
    intro hz
    have hbad : ‖y‖ = 0 := by rw [← hsy, hz, hzero]
    exact hynorm.ne' hbad
  let x : E := (s / ‖y‖) • y
  have hxnorm : ‖x‖ = s := by
    dsimp only [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs hynorm.le),
      div_mul_cancel₀ _ hynorm.ne']
  refine ⟨x, hxnorm, ?_⟩
  rw [map, hxnorm, hsy]
  dsimp only [x]
  rw [smul_smul]
  have hc : (‖y‖ / s) * (s / ‖y‖) = 1 := by
    field_simp [hsne, hynorm.ne']
  rw [hc, one_smul]

/-- Every original closed source ball maps exactly onto its prescribed closed
target ball, including radius zero and the singleton zero-dimensional model. -/
theorem image_closedBall (a : ℝ) (ha : 0 ≤ a) :
    map (E := E) ρ '' closedBall (0 : E) a = closedBall (0 : E) (ρ a) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_closedBall, dist_zero_right, norm_map ρ hzero hmono]
    exact hmono.monotoneOn (norm_nonneg x) ha
      (by simpa only [mem_closedBall, dist_zero_right] using hx)
  · intro hy
    have hyI : ‖y‖ ∈ Icc (0 : ℝ) (ρ a) :=
      ⟨norm_nonneg y, by simpa only [mem_closedBall, dist_zero_right] using hy⟩
    rw [← scalar_image_Icc ρ hzero hmono hcont a ha] at hyI
    obtain ⟨s, hs, hsy⟩ := hyI
    by_cases hyzero : y = 0
    · subst y
      exact ⟨0, mem_closedBall_self ha, map_zero ρ⟩
    · obtain ⟨x, hxnorm, hxy⟩ := exists_preimage_of_scalar_eq ρ hzero s hs.1 y hyzero hsy
      exact ⟨x, by simpa only [mem_closedBall, dist_zero_right, hxnorm] using hs.2, hxy⟩

/-- Every original open source ball maps exactly onto its prescribed open
target ball, also when both are empty at radius zero. -/
theorem image_ball (a : ℝ) (ha : 0 ≤ a) :
    map (E := E) ρ '' ball (0 : E) a = ball (0 : E) (ρ a) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_ball, dist_zero_right, norm_map ρ hzero hmono]
    exact hmono (norm_nonneg x) ha
      (by simpa only [mem_ball, dist_zero_right] using hx)
  · intro hy
    have hyI : ‖y‖ ∈ Ico (0 : ℝ) (ρ a) :=
      ⟨norm_nonneg y, by simpa only [mem_ball, dist_zero_right] using hy⟩
    rw [← scalar_image_Ico ρ hzero hmono hcont a ha] at hyI
    obtain ⟨s, hs, hsy⟩ := hyI
    by_cases hyzero : y = 0
    · subst y
      exact ⟨0, mem_ball_self (lt_of_le_of_lt hs.1 hs.2), map_zero ρ⟩
    · obtain ⟨x, hxnorm, hxy⟩ := exists_preimage_of_scalar_eq ρ hzero s hs.1 y hyzero hsy
      exact ⟨x, by simpa only [mem_ball, dist_zero_right, hxnorm] using hs.2, hxy⟩

/-- The actual image can be proper and bounded; it is this literal union
of original open target balls, not an assumed copy of the entire model. -/
theorem range_map : range (map (E := E) ρ) = ⋃ n : ℕ, ball (0 : E) (ρ n) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    apply mem_iUnion.mpr
    refine ⟨n, ?_⟩
    rw [← image_ball ρ hzero hmono hcont n (Nat.cast_nonneg n)]
    exact ⟨x, by simpa only [mem_ball, dist_zero_right] using hn, rfl⟩
  · intro hy
    obtain ⟨n, hn⟩ := mem_iUnion.mp hy
    rw [← image_ball ρ hzero hmono hcont n (Nat.cast_nonneg n)] at hn
    exact image_subset_range _ _ hn

end Model

/-- The actual positive-radius map, retaining the original scalar coordinate. -/
@[expose] def positiveScalar (s : Ioi (0 : ℝ)) : Ioi (0 : ℝ) :=
  ⟨ρ s.val, scalar_pos ρ hzero hmono s.val s.property⟩

/-- The strictly increasing positive-radius scalar is an open map onto its
actual possibly bounded open image. This uses one-dimensional IVT only. -/
theorem isOpenMap_positiveScalar : IsOpenMap (positiveScalar ρ hzero hmono) := by
  let k : Ioi (0 : ℝ) → ℝ := fun s => ρ s.val
  have hkcont : Continuous k :=
    hcont.comp_continuous continuous_subtype_val (fun s => s.property.le)
  have hkmono : StrictMono k := fun s t hst => hmono s.property.le t.property.le hst
  have hkrange : range k = ⋃ n : ℕ, Ioo (0 : ℝ) (ρ n) := by
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_gt s.val
      exact mem_iUnion.mpr ⟨n, scalar_pos ρ hzero hmono s.val s.property,
        hmono s.property.le (Nat.cast_nonneg n) hn⟩
    · intro hy
      obtain ⟨n, hn⟩ := mem_iUnion.mp hy
      rw [← scalar_image_Ioo ρ hzero hmono hcont n (Nat.cast_nonneg n)] at hn
      obtain ⟨s, hs, hsy⟩ := hn
      exact ⟨⟨s, hs.1⟩, hsy⟩
  have hkopen : IsOpen (range k) := by
    rw [hkrange]
    exact isOpen_iUnion fun _ => isOpen_Ioo
  let : PreconnectedSpace (Ioi (0 : ℝ)) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  have hkembed : IsOpenEmbedding k :=
    ⟨hkmono.isEmbedding_of_ordConnected (isPreconnected_range hkcont).ordConnected, hkopen⟩
  exact hkembed.isOpenMap.subtype_mk (fun s => scalar_pos ρ hzero hmono s.val s.property)

section Openness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual openness away from zero is transported through original polar
coordinates. At zero it follows from the exact original ball images. -/
theorem isOpenMap_map : IsOpenMap (map (E := E) ρ) := by
  let e := homeomorphUnitSphereProd E
  let q : ({0}ᶜ : Set E) → ({0}ᶜ : Set E) := fun x =>
    e.symm ((e x).1, positiveScalar ρ hzero hmono (e x).2)
  have hqopen : IsOpenMap q :=
    e.symm.isOpenMap.comp
      ((IsOpenMap.id.prodMap (isOpenMap_positiveScalar ρ hzero hmono hcont)).comp e.isOpenMap)
  have hqval (x : ({0}ᶜ : Set E)) : (q x).val = map ρ x.val := by
    simp only [q, e, homeomorphUnitSphereProd_symm_apply_coe, positiveScalar,
      homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe]
    rw [map, smul_smul, div_eq_mul_inv]
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨x, hx, rfl⟩
  by_cases hxzero : x = 0
  · subst x
    rw [map_zero]
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
    have hsub : ball (0 : E) (ρ ε) ⊆ map ρ '' U := by
      rw [← image_ball ρ hzero hmono hcont ε hε.le]
      exact image_mono hεU
    exact mem_of_superset (Metric.ball_mem_nhds (0 : E)
      (scalar_pos ρ hzero hmono ε hε)) hsub
  · let x' : ({0}ᶜ : Set E) :=
      ⟨x, by simpa only [mem_compl_iff, mem_singleton_iff] using hxzero⟩
    let A : Set E := Subtype.val '' (q '' (Subtype.val ⁻¹' U))
    have hopen : IsOpen ({0}ᶜ : Set E) := isClosed_singleton.isOpen_compl
    have hAopen : IsOpen A := hopen.isOpenMap_subtype_val _
      (hqopen _ (hU.preimage continuous_subtype_val))
    have hxA : map ρ x ∈ A := ⟨q x', ⟨x', hx, rfl⟩, hqval x'⟩
    apply mem_of_superset (hAopen.mem_nhds hxA)
    rintro z ⟨v, ⟨w, hw, hqw⟩, hvz⟩
    exact ⟨w.val, hw, (hqval w).symm.trans ((congrArg Subtype.val hqw).trans hvz)⟩

/-- The actual radial map is an open embedding on any original real normed
model, including the zero model and when the scalar image is bounded. -/
theorem isOpenEmbedding_map : IsOpenEmbedding (map (E := E) ρ) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_map ρ hzero hmono hcont) (injective_map ρ hzero hmono)
    (isOpenMap_map ρ hzero hmono hcont)

end Openness

omit hzero hmono hcont

section Parameters

variable {P E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual joint radial evaluation for any jointly continuous scalar family.
The zero case is proved by the exact norm tending to zero; the inverse or
unboundedness of the scalar family is never assumed. -/
theorem continuous_parametric_map (f : P → ℝ → ℝ)
    (hf : Continuous fun z : P × ℝ => f z.1 z.2)
    (hfzero : ∀ p, f p 0 = 0) (hfmono : ∀ p, StrictMonoOn (f p) (Ici 0)) :
    Continuous fun z : P × E => map (f z.1) z.2 := by
  have hnorm : Continuous fun z : P × E => f z.1 ‖z.2‖ :=
    hf.comp (continuous_fst.prodMk continuous_snd.norm)
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hx : z.2 = 0
  · change Tendsto (fun w : P × E => map (f w.1) w.2) (𝓝 z)
      (𝓝 (map (f z.1) z.2))
    rw [hx, map_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have heq : (fun w : P × E => ‖map (f w.1) w.2‖) =
        (fun w : P × E => f w.1 ‖w.2‖) :=
      funext fun w => norm_map (f w.1) (hfzero w.1) (hfmono w.1) w.2
    rw [heq]
    simpa only [hx, norm_zero, hfzero] using (hnorm.tendsto z)
  · exact (hnorm.continuousAt.div continuous_snd.norm.continuousAt
      (norm_ne_zero_iff.mpr hx)).smul continuous_snd.continuousAt

/-- A compact-open scalar family gives the actual compact-open radial family.
Only the scalar real line needs local compactness for uncurrying. -/
@[expose] def family (f : C(P, C(ℝ, ℝ)))
    (hfzero : ∀ p, f p 0 = 0) (hfmono : ∀ p, StrictMonoOn (f p) (Ici 0)) : C(P, C(E, E)) :=
  ⟨fun p => ⟨map (f p), continuous_map (f p) (hfzero p) (hfmono p)
      (f p).continuous.continuousOn⟩,
    ContinuousMap.continuous_of_continuous_uncurry _
      (continuous_parametric_map (fun p s => f p s)
        (ContinuousMap.continuous_uncurry_of_continuous f) hfzero hfmono)⟩

theorem family_apply (f : C(P, C(ℝ, ℝ)))
    (hfzero : ∀ p, f p 0 = 0) (hfmono : ∀ p, StrictMonoOn (f p) (Ici 0))
    (p : P) (x : E) :
    family f hfzero hfmono p x = (f p ‖x‖ / ‖x‖) • x := rfl

theorem isOpenEmbedding_family (f : C(P, C(ℝ, ℝ)))
    (hfzero : ∀ p, f p 0 = 0) (hfmono : ∀ p, StrictMonoOn (f p) (Ici 0)) (p : P) :
    IsOpenEmbedding (family (E := E) f hfzero hfmono p) :=
  isOpenEmbedding_map (f p) (hfzero p) (hfmono p) (f p).continuous.continuousOn

end Parameters

end Smoothability.RadialReparametrization
