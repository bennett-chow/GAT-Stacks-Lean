/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SolitonReverse

/-!
# Self-similar slice maps and metric solitons

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Example 3.44
(p. 1158), through Proposition 3.43 (a)–(c). The example has no arXiv environment.

Example 3.44 checks Properties (a)–(c) of Proposition 3.43 for diffeomorphisms of a gradient
shrinking soliton, used as maps from the time-`t` slice to the time-`λ² t` slice.
`SelfSimilarMaps` records such maps `ψ_λ : 𝒳_t → 𝒳_{λ² t}`, `λ ∈ (0, 1]`, with the properties:
- `ψ_λ` multiplies distances by `λ` and is onto;
- `(ψ_λ)_* ν_{x;s} = ν_{ψ_λ(x); λ² s}`;
- `ψ_{λ₁} ∘ ψ_{λ₂} = ψ_{λ₁λ₂}`, through the canonical time identity.

These are exactly the conclusions `dist_psi`, `psi_surjective`, `map_psi_kernel` and `psi_comp`
of an arbitrary `SelfSimilarity`. Conversely, `SelfSimilarMaps.toSelfSimilarity` assembles the
flow isometries of source (a) from them. Its maps `ψ_λ` are the given ones
(`toSelfSimilarity_psi`).

With `H`-concentration and one nonempty slice, the reverse direction of Proposition 3.43
(`SolitonReverse.lean`) then gives:
- `existsUnique_map_invariant`: exactly one conjugate heat flow satisfies source (c),
  `(ψ_λ)_* μ_t = μ_{λ² t}`;
- `isMetricSoliton_of_map_invariant`: every conjugate heat flow satisfying (c) makes the flow a
  metric soliton. This is the final step of Example 3.44.

No moment assumption is made on the potential flow.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

universe u

noncomputable section

namespace Bamler

namespace IsSolitonTimes

variable {I : Set ℝ} (hI : IsSolitonTimes I)

/-- The `λ²` scaling of the original time of a rescaled time `t'` is `t'` itself. -/
theorem scaledTime_parabolicPreTime (c : ℝ≥0) [NeZero c] (hc1 : c ≤ 1)
    (t' : MetricFlow.parabolicTimes I c 0) :
    hI.scaledTime c (pos_iff_ne_zero.mpr (NeZero.ne c)) hc1 (MetricFlow.parabolicPreTime t') =
      ⟨t', hI.parabolicTimes_subset c hc1 t'.2⟩ := by
  apply Subtype.ext
  simp only [coe_scaledTime, MetricFlow.coe_parabolicPreTime, sub_zero]
  exact mul_div_cancel₀ _ (pow_ne_zero 2 (NNReal.coe_ne_zero.mpr (NeZero.ne c)))

end IsSolitonTimes

namespace MetricFlow

variable {I : Set ℝ}

/-- **Self-similar slice maps** of a metric flow over a soliton time set (journal Example 3.44,
Proposition 3.43 (a), (b)): maps `ψ_λ : 𝒳_t → 𝒳_{λ² t}` for `λ ∈ (0, 1]` that scale distances by
`λ`, are onto, transport conjugate heat kernels and compose. -/
structure SelfSimilarMaps (hI : IsSolitonTimes I) (F : MetricFlow.{u} I) where
  /-- The map `ψ_λ : 𝒳_t → 𝒳_{λ² t}`. -/
  map : ∀ (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I),
    F.Slice t → F.Slice (hI.scaledTime c hc0 hc1 t)
  /-- `ψ_λ` multiplies distances by `λ`. -/
  dist_map : ∀ (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I) (x y : F.Slice t),
    dist (map c hc0 hc1 t x) (map c hc0 hc1 t y) = c * dist x y
  /-- `ψ_λ` is onto. -/
  surjective : ∀ (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I),
    Function.Surjective (map c hc0 hc1 t)
  /-- `(ψ_λ)_* ν_{x;s} = ν_{ψ_λ(x); λ² s}`. -/
  map_kernel : ∀ (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) {s t : I} (hst : s ≤ t)
    (x : F.Slice t), (F.kernel s t hst x).map (map c hc0 hc1 s) =
      F.kernel _ _ (hI.scaledTime_mono c hc0 hc1 hst) (map c hc0 hc1 t x)
  /-- `ψ_{λ₁} ∘ ψ_{λ₂} = ψ_{λ₁λ₂}`, through the canonical time identity. -/
  comp : ∀ (c₁ c₂ : ℝ≥0) (h₁0 : 0 < c₁) (h₁1 : c₁ ≤ 1) (h₂0 : 0 < c₂) (h₂1 : c₂ ≤ 1)
    (t : I) (x : F.Slice t),
    map c₁ h₁0 h₁1 _ (map c₂ h₂0 h₂1 t x) =
      F.sliceCongr (hI.scaledTime_mul c₁ c₂ h₁0 h₁1 h₂0 h₂1 t)
        (map (c₁ * c₂) (mul_pos h₁0 h₂0) (mul_le_one' h₁1 h₂1) t x)

namespace SelfSimilarMaps

variable {hI : IsSolitonTimes I} {F : MetricFlow.{u} I} (S : SelfSimilarMaps hI F)

/-- Relabelling the source time commutes with `ψ_λ`. -/
theorem map_sliceCongr (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) {t t' : I} (h : t = t')
    (x : F.Slice t) :
    S.map c hc0 hc1 t' (F.sliceCongr h x) =
      F.sliceCongr (congrArg (hI.scaledTime c hc0 hc1) h) (S.map c hc0 hc1 t x) := by
  subst h
  rfl

/-- `ψ_λ` is continuous. -/
theorem continuous_map (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I) :
    Continuous (S.map c hc0 hc1 t) :=
  (LipschitzWith.of_dist_le_mul fun x y => (S.dist_map c hc0 hc1 t x y).le).continuous

/-- `ψ_λ` is measurable. -/
theorem measurable_map (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I) :
    Measurable (S.map c hc0 hc1 t) :=
  (S.continuous_map c hc0 hc1 t).measurable

/-- The slice function of the flow isometry `ψ_λ` at a rescaled time `t'`. -/
def isoFun (c : ℝ≥0) [NeZero c] (hc1 : c ≤ 1) (t' : parabolicTimes I c 0)
    (z : (F.parabolicRescale c 0).Slice t') :
    (F.restrict (hI.parabolicTimes_subset c hc1)).Slice t' :=
  F.sliceCongr (hI.scaledTime_parabolicPreTime c hc1 t')
    (S.map c (pos_iff_ne_zero.mpr (NeZero.ne c)) hc1 _ (ScaledMetric.val z))

/-- The slice function of `ψ_λ` is an isometry from the rescaled slice. -/
theorem isometry_isoFun (c : ℝ≥0) [NeZero c] (hc1 : c ≤ 1) (t' : parabolicTimes I c 0) :
    Isometry (S.isoFun c hc1 t') := by
  refine Isometry.of_dist_eq fun z w => ?_
  change dist (F.sliceCongr _ (S.map c _ hc1 _ (ScaledMetric.val z)))
      (F.sliceCongr _ (S.map c _ hc1 _ (ScaledMetric.val w))) =
    (c : ℝ) * dist (ScaledMetric.val z) (ScaledMetric.val w)
  rw [IsometryEquiv.dist_eq, S.dist_map]

/-- The slice function of `ψ_λ` is onto. -/
theorem surjective_isoFun (c : ℝ≥0) [NeZero c] (hc1 : c ≤ 1) (t' : parabolicTimes I c 0) :
    Function.Surjective (S.isoFun c hc1 t') := by
  intro w
  obtain ⟨x, hx⟩ := S.surjective c (pos_iff_ne_zero.mpr (NeZero.ne c)) hc1
    (parabolicPreTime t') ((F.sliceCongr (hI.scaledTime_parabolicPreTime c hc1 t')).symm w)
  refine ⟨ScaledMetric.mk x, ?_⟩
  change F.sliceCongr (hI.scaledTime_parabolicPreTime c hc1 t') (S.map c _ hc1 _ x) = w
  rw [hx]
  exact (F.sliceCongr _).apply_symm_apply w

/-- The slice isometries of `ψ_λ`, from the rescaled slices onto `𝒳_{λ² I}`. -/
def isoSlice (c : ℝ≥0) [NeZero c] (hc1 : c ≤ 1) (t' : parabolicTimes I c 0) :
    (F.parabolicRescale c 0).Slice t' ≃ᵢ (F.restrict (hI.parabolicTimes_subset c hc1)).Slice t'
    where
  toEquiv := Equiv.ofBijective (S.isoFun c hc1 t')
    ⟨(S.isometry_isoFun c hc1 t').injective, S.surjective_isoFun c hc1 t'⟩
  isometry_toFun := S.isometry_isoFun c hc1 t'

/-- The slice isometry of `ψ_λ` is its slice function. -/
theorem isoSlice_apply (c : ℝ≥0) [NeZero c] (hc1 : c ≤ 1) (t' : parabolicTimes I c 0)
    (z : (F.parabolicRescale c 0).Slice t') : S.isoSlice c hc1 t' z = S.isoFun c hc1 t' z :=
  rfl

/-- **Source (a)**: `ψ_λ` is a flow isometry from the parabolic rescaling of `𝒳` by `λ` onto
`𝒳_{λ² I}`. -/
def iso (c : ℝ≥0) [NeZero c] (hc1 : c ≤ 1) :
    FlowIsometry (F.parabolicRescale c 0) (F.restrict (hI.parabolicTimes_subset c hc1)) where
  slice := S.isoSlice c hc1
  map_kernel s' t' h x := by
    have hc0 : 0 < c := pos_iff_ne_zero.mpr (NeZero.ne c)
    obtain ⟨x₀, rfl⟩ := (F.parabolicRescaleEquiv c 0 t').surjective x
    have hst := parabolicPreTime_le_iff.mpr h
    have h1 := S.map_kernel c hc0 hc1 hst x₀
    have h2 := map_sliceCongr_kernel F (hI.scaledTime_parabolicPreTime c hc1 s')
      (hI.scaledTime_parabolicPreTime c hc1 t') (hI.scaledTime_mono c hc0 hc1 hst) h
      (S.map c hc0 hc1 _ x₀)
    rw [parabolicRescale_kernel_apply, Measure.map_map (S.isoSlice c hc1 s').continuous.measurable
      (MeasurableEquiv.measurable _)]
    calc _ = ((F.kernel _ _ hst x₀).map (S.map c hc0 hc1 _)).map
          (F.sliceCongr (hI.scaledTime_parabolicPreTime c hc1 s')) :=
        (Measure.map_map (F.sliceCongr _).continuous.measurable
          (S.measurable_map c hc0 hc1 _)).symm
      _ = _ := by
        rw [h1]
        exact h2

/-- The maps of the flow isometries `S.iso` are the given maps `ψ_λ`. -/
theorem rescalingPsi_iso (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I) (x : F.Slice t) :
    rescalingPsi hI (fun c _ hc1 => S.iso c hc1) c hc0 hc1 t x = S.map c hc0 hc1 t x := by
  have : NeZero c := ⟨hc0.ne'⟩
  change F.sliceCongr _ (F.sliceCongr _ (S.map c _ hc1 _
    (F.sliceCongr (parabolicPreTime_postTime (c := c) (t₀ := 0) t).symm x))) = _
  rw [S.map_sliceCongr, sliceCongr_sliceCongr, sliceCongr_sliceCongr]
  rfl

/-- **Self-similar slice maps give the self-similarities** of journal Proposition 3.43 (a), (b). -/
def toSelfSimilarity : SelfSimilarity hI F where
  iso c _ hc1 := S.iso c hc1
  comp c₁ c₂ h₁0 h₁1 h₂0 h₂1 t x := by
    simp only [S.rescalingPsi_iso]
    exact S.comp c₁ c₂ h₁0 h₁1 h₂0 h₂1 t x

/-- The maps `ψ_λ` of `toSelfSimilarity` are the given maps. -/
@[simp] theorem toSelfSimilarity_psi (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I)
    (x : F.Slice t) : S.toSelfSimilarity.psi c hc0 hc1 t x = S.map c hc0 hc1 t x :=
  S.rescalingPsi_iso c hc0 hc1 t x

/-- Source (c) for the given maps: `(ψ_λ)_* μ_t = μ_{λ² t}` for every `λ ∈ (0, 1]`. -/
def IsInvariant (μ : F.ConjugateHeatFlow) : Prop :=
  ∀ (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I),
    (μ.probability t : Measure (F.Slice t)).map (S.map c hc0 hc1 t) =
      μ.probability (hI.scaledTime c hc0 hc1 t)

/-- Source (c) for the given maps is source (c) for the maps of `toSelfSimilarity`. -/
theorem isInvariant_iff (μ : F.ConjugateHeatFlow) :
    S.IsInvariant μ ↔ ∀ (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I),
      (μ.probability t : Measure (F.Slice t)).map (S.toSelfSimilarity.psi c hc0 hc1 t) =
        μ.probability (hI.scaledTime c hc0 hc1 t) := by
  have h (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I) :
      S.toSelfSimilarity.psi c hc0 hc1 t = S.map c hc0 hc1 t :=
    funext (S.toSelfSimilarity_psi c hc0 hc1 t)
  simp only [IsInvariant, h]

variable {H : ℝ≥0} (hF : F.IsHConcentrated H) {t₀ : I} (hne : Nonempty (F.Slice t₀))
include hF hne

/-- **Existence and uniqueness of the potential flow.** On an `H`-concentrated metric flow with
self-similar slice maps and one nonempty slice, exactly one conjugate heat flow satisfies source
(c) of journal Proposition 3.43 for the given maps. No moment assumption is made. -/
theorem existsUnique_isInvariant : ∃! μ : F.ConjugateHeatFlow, S.IsInvariant μ := by
  refine ⟨S.toSelfSimilarity.flow hF hne, ?_, fun ν hν => ?_⟩
  · exact (S.isInvariant_iff _).mpr (S.toSelfSimilarity.map_psi_flow hF hne)
  · exact S.toSelfSimilarity.eq_flow_of_map_psi hF hne ν ((S.isInvariant_iff ν).mp hν)

/-- **Journal Example 3.44, final step.** On an `H`-concentrated metric flow with self-similar slice
maps and one nonempty slice, every conjugate heat flow satisfying source (c) of journal
Proposition 3.43 for the given maps is the potential flow of a metric soliton. -/
theorem isMetricSoliton_of_isInvariant {μ : F.ConjugateHeatFlow} (hμ : S.IsInvariant μ) :
    IsMetricSoliton F μ := by
  rw [S.toSelfSimilarity.eq_flow_of_map_psi hF hne μ ((S.isInvariant_iff μ).mp hμ)]
  exact S.toSelfSimilarity.isMetricSoliton_flow hF hne

/-- **Metric soliton, existence form.** An `H`-concentrated metric flow with self-similar slice
maps and one nonempty slice carries a unique invariant conjugate heat flow, and it is the
potential flow of a metric soliton. -/
theorem exists_isMetricSoliton :
    ∃ μ : F.ConjugateHeatFlow, IsMetricSoliton F μ ∧ S.IsInvariant μ ∧
      ∀ ν : F.ConjugateHeatFlow, S.IsInvariant ν → ν = μ := by
  obtain ⟨μ, hμ, huniq⟩ := S.existsUnique_isInvariant hF hne
  exact ⟨μ, S.isMetricSoliton_of_isInvariant hF hne hμ, hμ, huniq⟩

end SelfSimilarMaps

end MetricFlow

end Bamler
