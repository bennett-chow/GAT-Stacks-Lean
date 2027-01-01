/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SolitonSymmetry
import RicciFlow.Bamler.MetricFlow.SliceCongrComposition

/-!
# Self-similarities of metric flows over soliton time sets

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Proposition 3.43, reverse direction (p. 1158); arXiv 2008.09298v2,
`Prop_metric_soliton_properties`.

The input of the reverse direction is a family of self-similarities of a metric flow `𝒳` over a
soliton time set `I`:
- (a) for each `λ ∈ (0, 1]`, a flow isometry `ψ_λ` from the parabolic rescaling of `𝒳` by `λ`
  onto `𝒳_{λ² I}`;
- (b) `ψ_{λ₁} ∘ ψ_{λ₂} = ψ_{λ₁λ₂}`, through the canonical time identity
  `IsSolitonTimes.scaledTime_mul`.

`SelfSimilarity` consists of exactly these data. In particular, the following are derived and not
assumed:
- the scale-one identity `ψ_1 = id` (`SelfSimilarity.psi_one`), from (b) and injectivity;
- the time-to-time maps `forward r t : 𝒳_r → 𝒳_t` for `r ≤ t`, with:
  - their composition law (`forward_forward`);
  - distance scaling (`dist_forward`);
  - kernel transport (`map_forward_kernel`);
- the transfer equivalences `𝒳_t ≃ 𝒳_{t'}` between arbitrary times, with:
  - their cocycle law (`transfer_transfer`);
  - their distance law (`solitonScale_mul_dist_transfer`);
  - kernel transport (`map_transfer_kernel`).

One nonempty slice makes every slice nonempty (`nonempty_slice`). Every metric soliton model induces
self-similarities whose maps are the model's `ψ_λ` (`SolitonModel.selfSimilarity`).
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

universe u v

noncomputable section

namespace Bamler

namespace MetricFlow

/-- The scale `√(t/r)` taking a time `r` to a later time `t` of a soliton time set. -/
def forwardScale (r t : ℝ) : ℝ≥0 := NNReal.sqrt (Real.toNNReal (t / r))

end MetricFlow

namespace IsSolitonTimes

variable {I : Set ℝ} (hI : IsSolitonTimes I)
include hI

/-- The parabolically rescaled time `λ² t`, viewed in `I`, is the scaled time. -/
theorem parabolicPostTime_eq_scaledTime (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I) :
    have : NeZero c := ⟨hc0.ne'⟩
    (⟨(MetricFlow.parabolicPostTime (c := c) (t₀ := 0) t : ℝ),
      hI.parabolicTimes_subset c hc1 (MetricFlow.parabolicPostTime t).2⟩ : I) =
      hI.scaledTime c hc0 hc1 t := by
  apply Subtype.ext
  simp [MetricFlow.parabolicPostTime, IsSolitonTimes.scaledTime]

/-- The `λ²` time scaling is monotone. -/
theorem scaledTime_mono (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) {s t : I} (hst : s ≤ t) :
    hI.scaledTime c hc0 hc1 s ≤ hI.scaledTime c hc0 hc1 t := by
  change (c : ℝ) ^ 2 * s ≤ (c : ℝ) ^ 2 * t
  exact mul_le_mul_of_nonneg_left hst (sq_nonneg _)

/-- The scaled time `λ² t` is not earlier than `t`. -/
theorem le_scaledTime (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I) :
    t ≤ hI.scaledTime c hc0 hc1 t := by
  have ht := hI.neg t.2
  change (t : ℝ) ≤ (c : ℝ) ^ 2 * t
  have h1 : (c : ℝ) ^ 2 ≤ 1 := pow_le_one₀ c.2 (NNReal.coe_le_one.mpr hc1)
  nlinarith

/-- The scale `√(t/r)` between two times is positive. -/
theorem forwardScale_pos (r t : I) : 0 < MetricFlow.forwardScale r t :=
  NNReal.sqrt_pos.mpr (Real.toNNReal_pos.mpr (div_pos_of_neg_of_neg (hI.neg t.2) (hI.neg r.2)))

/-- The scale `√(t/r)` from a time `r` to a later time `t` is at most one. -/
theorem forwardScale_le_one {r t : I} (h : r ≤ t) : MetricFlow.forwardScale r t ≤ 1 := by
  rw [MetricFlow.forwardScale, NNReal.sqrt_le_one, Real.toNNReal_le_one]
  exact (div_le_one_of_neg (hI.neg r.2)).mpr h

/-- `(√(t/r))² r = t`. -/
theorem coe_forwardScale_sq_mul (r t : I) : (MetricFlow.forwardScale r t : ℝ) ^ 2 * r = t := by
  rw [MetricFlow.forwardScale, ← NNReal.coe_pow, NNReal.sq_sqrt, Real.coe_toNNReal _
    (div_pos_of_neg_of_neg (hI.neg t.2) (hI.neg r.2)).le, div_mul_cancel₀ _ (hI.neg r.2).ne]

/-- A scale `λ` with `λ² r = t` is `√(t/r)`. -/
theorem forwardScale_eq {r t : I} {c : ℝ≥0} (hc : (c : ℝ) ^ 2 * r = t) :
    MetricFlow.forwardScale r t = c := by
  rw [MetricFlow.forwardScale, ← hc, mul_div_cancel_right₀ _ (hI.neg r.2).ne, ← NNReal.coe_pow,
    Real.toNNReal_coe, NNReal.sqrt_sq]

end IsSolitonTimes

namespace MetricFlow

variable {I : Set ℝ}

/-- The slice maps `ψ_λ : 𝒳_t → 𝒳_{λ² t}` of a family of source (a) flow isometries. -/
def rescalingPsi (hI : IsSolitonTimes I) {F : MetricFlow.{u} I}
    (ι : ∀ (c : ℝ≥0) [NeZero c] (hc1 : c ≤ 1),
      FlowIsometry (F.parabolicRescale c 0) (F.restrict (hI.parabolicTimes_subset c hc1)))
    (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I) (x : F.Slice t) :
    F.Slice (hI.scaledTime c hc0 hc1 t) :=
  have : NeZero c := ⟨hc0.ne'⟩
  F.sliceCongr (hI.parabolicPostTime_eq_scaledTime c hc0 hc1 t)
    ((ι c hc1).slice (parabolicPostTime t)
      (F.parabolicRescaleEquiv c 0 _ (F.sliceCongr (parabolicPreTime_postTime t).symm x)))

/-- **Self-similarities** of a metric flow over a soliton time set: the input of the reverse
direction of journal Proposition 3.43. The data are exactly:
- source (a), as the existing `FlowIsometry` API;
- source (b), through the canonical time identity.

No potential, compatibility, uniqueness, variance or scale-one statement is a field. -/
structure SelfSimilarity (hI : IsSolitonTimes I) (F : MetricFlow.{u} I) where
  /-- Source (a): `ψ_λ` is a flow isometry from the rescaling by `λ` onto `𝒳_{λ² I}`. -/
  iso : ∀ (c : ℝ≥0) [NeZero c] (hc1 : c ≤ 1),
    FlowIsometry (F.parabolicRescale c 0) (F.restrict (hI.parabolicTimes_subset c hc1))
  /-- Source (b): `ψ_{λ₁} ∘ ψ_{λ₂} = ψ_{λ₁λ₂}`, through the canonical time identity. -/
  comp : ∀ (c₁ c₂ : ℝ≥0) (h₁0 : 0 < c₁) (h₁1 : c₁ ≤ 1) (h₂0 : 0 < c₂) (h₂1 : c₂ ≤ 1)
    (t : I) (x : F.Slice t),
    rescalingPsi hI iso c₁ h₁0 h₁1 _ (rescalingPsi hI iso c₂ h₂0 h₂1 t x) =
      F.sliceCongr (hI.scaledTime_mul c₁ c₂ h₁0 h₁1 h₂0 h₂1 t)
        (rescalingPsi hI iso (c₁ * c₂) (mul_pos h₁0 h₂0) (mul_le_one' h₁1 h₂1) t x)

namespace SelfSimilarity

variable {hI : IsSolitonTimes I} {F : MetricFlow.{u} I} (S : SelfSimilarity hI F)

/-! ### The maps `ψ_λ` -/

/-- The self-similarity `ψ_λ : 𝒳_t → 𝒳_{λ² t}`. -/
def psi (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I) :
    F.Slice t → F.Slice (hI.scaledTime c hc0 hc1 t) :=
  rescalingPsi hI S.iso c hc0 hc1 t

/-- Source (b) for `psi`. -/
theorem psi_comp (c₁ c₂ : ℝ≥0) (h₁0 : 0 < c₁) (h₁1 : c₁ ≤ 1) (h₂0 : 0 < c₂) (h₂1 : c₂ ≤ 1)
    (t : I) (x : F.Slice t) :
    S.psi c₁ h₁0 h₁1 _ (S.psi c₂ h₂0 h₂1 t x) =
      F.sliceCongr (hI.scaledTime_mul c₁ c₂ h₁0 h₁1 h₂0 h₂1 t)
        (S.psi (c₁ * c₂) (mul_pos h₁0 h₂0) (mul_le_one' h₁1 h₂1) t x) :=
  S.comp c₁ c₂ h₁0 h₁1 h₂0 h₂1 t x

/-- Relabelling the source time commutes with `ψ_λ`. -/
theorem psi_sliceCongr (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) {t t' : I} (h : t = t')
    (x : F.Slice t) :
    S.psi c hc0 hc1 t' (F.sliceCongr h x) =
      F.sliceCongr (congrArg (hI.scaledTime c hc0 hc1) h) (S.psi c hc0 hc1 t x) := by
  subst h
  rfl

/-- Equal scales give equal maps, through the canonical time identity. -/
theorem psi_congr {c c' : ℝ≥0} (h : c = c') (hc0 : 0 < c) (hc1 : c ≤ 1) (hc0' : 0 < c')
    (hc1' : c' ≤ 1) (t : I) (x : F.Slice t) :
    S.psi c hc0 hc1 t x = F.sliceCongr (by subst h; rfl) (S.psi c' hc0' hc1' t x) := by
  subst h
  rfl

/-- `ψ_λ` multiplies distances by `λ`. -/
theorem dist_psi (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I) (x y : F.Slice t) :
    dist (S.psi c hc0 hc1 t x) (S.psi c hc0 hc1 t y) = c * dist x y := by
  have : NeZero c := ⟨hc0.ne'⟩
  exact ((F.sliceCongr _).dist_eq _ _).trans ((((S.iso c hc1).slice _).dist_eq _ _).trans
    ((F.dist_parabolicRescaleEquiv c 0 _ _ _).trans (congrArg _ ((F.sliceCongr _).dist_eq x y))))

theorem psi_injective (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I) :
    Function.Injective (S.psi c hc0 hc1 t) := by
  intro x y h
  have hd := S.dist_psi c hc0 hc1 t x y
  rw [h, dist_self] at hd
  exact dist_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left (NNReal.coe_ne_zero.mpr hc0.ne'))

theorem psi_surjective (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I) :
    Function.Surjective (S.psi c hc0 hc1 t) := by
  have : NeZero c := ⟨hc0.ne'⟩
  intro y
  obtain ⟨z, hz⟩ := ((S.iso c hc1).slice (parabolicPostTime t)).surjective
    ((F.sliceCongr (hI.parabolicPostTime_eq_scaledTime c hc0 hc1 t)).symm y)
  refine ⟨(F.sliceCongr (parabolicPreTime_postTime (c := c) (t₀ := 0) t).symm).symm
    ((F.parabolicRescaleEquiv c 0 _).symm z), ?_⟩
  change F.sliceCongr _ ((S.iso c hc1).slice _ (F.parabolicRescaleEquiv c 0 _
    ((F.sliceCongr _) ((F.sliceCongr _).symm ((F.parabolicRescaleEquiv c 0 _).symm z))))) = y
  rw [IsometryEquiv.apply_symm_apply, MeasurableEquiv.apply_symm_apply, hz,
    IsometryEquiv.apply_symm_apply]

/-- `ψ_λ` is continuous. -/
theorem continuous_psi (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I) :
    Continuous (S.psi c hc0 hc1 t) :=
  (LipschitzWith.of_dist_le_mul fun x y => (S.dist_psi c hc0 hc1 t x y).le).continuous

/-- Kernel transport composes along a composite map. -/
private theorem map_comp_eq {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : α → β} {g : β → γ} (hf : Measurable f) (hg : Measurable g)
    {μ : Measure α} {ν : Measure β} {ρ : Measure γ} (h₁ : μ.map f = ν) (h₂ : ν.map g = ρ) :
    μ.map (g ∘ f) = ρ := by
  rw [← Measure.map_map hg hf, h₁, h₂]

/-- The flow isometries (a) transport conjugate heat kernels, in rescaled-time form. -/
private theorem map_iso_kernel (c : ℝ≥0) [NeZero c] (hc1 : c ≤ 1)
    {s' t' : parabolicTimes I c 0} (h : s' ≤ t') (x : F.Slice (parabolicPreTime t')) :
    (F.kernel _ _ (parabolicPreTime_le_iff.mpr h) x).map
        ((S.iso c hc1).slice s' ∘ F.parabolicRescaleEquiv c 0 s') =
      F.kernel ⟨s', hI.parabolicTimes_subset c hc1 s'.2⟩ ⟨t', hI.parabolicTimes_subset c hc1 t'.2⟩
        h ((S.iso c hc1).slice t' (F.parabolicRescaleEquiv c 0 t' x)) := by
  have hk := (S.iso c hc1).map_kernel s' t' h (F.parabolicRescaleEquiv c 0 t' x)
  rw [parabolicRescale_kernel_apply, Measure.map_map
    ((S.iso c hc1).slice s').continuous.measurable (MeasurableEquiv.measurable _)] at hk
  exact hk

/-- `ψ_λ` transports conjugate heat kernels: `(ψ_λ)_* ν_{x;s} = ν_{ψ_λ(x); λ² s}`. -/
theorem map_psi_kernel (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) {s t : I} (hst : s ≤ t)
    (x : F.Slice t) :
    (F.kernel s t hst x).map (S.psi c hc0 hc1 s) =
      F.kernel _ _ (hI.scaledTime_mono c hc0 hc1 hst) (S.psi c hc0 hc1 t x) := by
  have : NeZero c := ⟨hc0.ne'⟩
  have hst' : parabolicPostTime (c := c) (t₀ := 0) s ≤ parabolicPostTime t :=
    (parabolicTimeOrderIso I c 0).monotone hst
  have hA := map_sliceCongr_kernel F (parabolicPreTime_postTime (c := c) (t₀ := 0) s).symm
    (parabolicPreTime_postTime (c := c) (t₀ := 0) t).symm hst (parabolicPreTime_le_iff.mpr hst') x
  have hB := S.map_iso_kernel c hc1 hst'
    (F.sliceCongr (parabolicPreTime_postTime (c := c) (t₀ := 0) t).symm x)
  have hC := map_sliceCongr_kernel F (hI.parabolicPostTime_eq_scaledTime c hc0 hc1 s)
    (hI.parabolicPostTime_eq_scaledTime c hc0 hc1 t) hst' (hI.scaledTime_mono c hc0 hc1 hst)
    ((S.iso c hc1).slice _ (F.parabolicRescaleEquiv c 0 _
      (F.sliceCongr (parabolicPreTime_postTime (c := c) (t₀ := 0) t).symm x)))
  exact map_comp_eq ((((S.iso c hc1).slice _).continuous.measurable.comp
      (MeasurableEquiv.measurable _)).comp (F.sliceCongr _).continuous.measurable)
    (F.sliceCongr _).continuous.measurable
    (map_comp_eq (F.sliceCongr _).continuous.measurable
      (((S.iso c hc1).slice _).continuous.measurable.comp (MeasurableEquiv.measurable _)) hA hB) hC

/-- **Scale one**: `ψ_1` is the identity, up to relabelling the equal time `1² t = t`. It is derived
from the composition law (b) and injectivity; it is not assumed. -/
theorem psi_one (t : I) (x : F.Slice t) :
    S.psi 1 one_pos le_rfl t x = F.sliceCongr (hI.scaledTime_one t).symm x := by
  have hcomp := S.psi_comp 1 1 one_pos le_rfl one_pos le_rfl t x
  rw [S.psi_congr (one_mul (1 : ℝ≥0)) _ _ one_pos le_rfl] at hcomp
  have hnat := S.psi_sliceCongr 1 one_pos le_rfl (hI.scaledTime_one t).symm x
  apply S.psi_injective 1 one_pos le_rfl _
  rw [hnat, hcomp, sliceCongr_sliceCongr]

/-! ### Time-to-time maps -/

variable (r t : I)

/-- The time-to-time self-similarity `𝒳_r → 𝒳_t` for `r ≤ t`: the map `ψ_λ` with `λ = √(t/r)`
(the corrected scale of the printed reverse proof). -/
def forward (h : r ≤ t) (x : F.Slice r) : F.Slice t :=
  F.sliceCongr (Subtype.ext (hI.coe_forwardScale_sq_mul r t))
    (S.psi (forwardScale r t) (hI.forwardScale_pos r t) (hI.forwardScale_le_one h) r x)

variable {r t}

/-- `forward r t` is `ψ_λ` for the scale `λ` with `λ² r = t`. -/
theorem forward_eq_psi (h : r ≤ t) (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hc : hI.scaledTime c hc0 hc1 r = t) (x : F.Slice r) :
    S.forward r t h x = F.sliceCongr hc (S.psi c hc0 hc1 r x) := by
  have he : forwardScale r t = c := hI.forwardScale_eq (congrArg Subtype.val hc)
  rw [forward, S.psi_congr he, sliceCongr_sliceCongr]

/-- `ψ_λ` is the time-to-time map to `λ² t`. -/
theorem psi_eq_forward (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I) :
    S.psi c hc0 hc1 t = S.forward t _ (hI.le_scaledTime c hc0 hc1 t) := by
  funext x
  rw [S.forward_eq_psi _ c hc0 hc1 rfl, sliceCongr_rfl]
  rfl

/-- The time-to-time maps are the identity at equal times. -/
@[simp] theorem forward_self (x : F.Slice t) : S.forward t t le_rfl x = x := by
  rw [S.forward_eq_psi le_rfl 1 one_pos le_rfl (hI.scaledTime_one t), psi_one,
    sliceCongr_sliceCongr, sliceCongr_rfl]
  rfl

/-- Composition law of the time-to-time maps, from source (b). -/
theorem forward_forward {u : I} (h₁ : r ≤ t) (h₂ : t ≤ u) (x : F.Slice r) :
    S.forward t u h₂ (S.forward r t h₁ x) = S.forward r u (h₁.trans h₂) x := by
  have h₁0 := hI.forwardScale_pos t u
  have h₂0 := hI.forwardScale_pos r t
  have h₁1 := hI.forwardScale_le_one h₂
  have h₂1 := hI.forwardScale_le_one h₁
  have hsc : hI.scaledTime (forwardScale t u * forwardScale r t) (mul_pos h₁0 h₂0)
      (mul_le_one' h₁1 h₂1) r = u := by
    apply Subtype.ext
    rw [IsSolitonTimes.coe_scaledTime, NNReal.coe_mul, mul_pow, mul_assoc,
      hI.coe_forwardScale_sq_mul r t, hI.coe_forwardScale_sq_mul t u]
  rw [S.forward_eq_psi (h₁.trans h₂) _ (mul_pos h₁0 h₂0) (mul_le_one' h₁1 h₂1) hsc,
    forward, forward, S.psi_sliceCongr, S.psi_comp, sliceCongr_sliceCongr,
    sliceCongr_sliceCongr]

/-- The time-to-time maps multiply distances by `√(t/r)`. -/
theorem dist_forward (h : r ≤ t) (x y : F.Slice r) :
    dist (S.forward r t h x) (S.forward r t h y) = forwardScale r t * dist x y := by
  rw [forward, forward, IsometryEquiv.dist_eq, dist_psi]

/-- The time-to-time maps in the scale-free form `√|r| d_t(f x, f y) = √|t| d_r(x, y)`. -/
theorem solitonScale_mul_dist_forward (h : r ≤ t) (x y : F.Slice r) :
    (solitonScale r : ℝ) * dist (S.forward r t h x) (S.forward r t h y) =
      solitonScale t * dist x y := by
  have hst : (solitonScale t : ℝ) = forwardScale r t * solitonScale r := by
    conv_lhs => rw [← hI.coe_forwardScale_sq_mul r t]
    rw [solitonScale_sq_mul, NNReal.coe_mul]
  rw [S.dist_forward h, hst]
  ring

theorem lipschitzWith_forward (h : r ≤ t) : LipschitzWith (forwardScale r t) (S.forward r t h) :=
  LipschitzWith.of_dist_le_mul fun x y => (S.dist_forward h x y).le

theorem continuous_forward (h : r ≤ t) : Continuous (S.forward r t h) :=
  (S.lipschitzWith_forward h).continuous

theorem measurable_forward (h : r ≤ t) : Measurable (S.forward r t h) :=
  (S.continuous_forward h).measurable

theorem forward_injective (h : r ≤ t) : Function.Injective (S.forward r t h) :=
  (F.sliceCongr _).injective.comp (S.psi_injective _ _ _ r)

theorem forward_surjective (h : r ≤ t) : Function.Surjective (S.forward r t h) :=
  (F.sliceCongr _).surjective.comp (S.psi_surjective _ _ _ r)

/-- **Kernel transport** for time-to-time maps of a common scale: if `s ≤ s'`, `t ≤ t'` and
`s'/s = t'/t`, then `(f_{s→s'})_* ν_{x;s} = ν_{f_{t→t'}(x); s'}`. -/
theorem map_forward_kernel {s t s' t' : I} (hst : s ≤ t) (hst' : s' ≤ t') (hs : s ≤ s')
    (ht : t ≤ t') (hr : (s' : ℝ) * t = s * t') (x : F.Slice t) :
    (F.kernel s t hst x).map (S.forward s s' hs) = F.kernel s' t' hst' (S.forward t t' ht x) := by
  have hc0 := hI.forwardScale_pos s s'
  have hc1 := hI.forwardScale_le_one hs
  have hcs : hI.scaledTime (forwardScale s s') hc0 hc1 s = s' :=
    Subtype.ext (hI.coe_forwardScale_sq_mul s s')
  have hct : hI.scaledTime (forwardScale s s') hc0 hc1 t = t' := by
    apply Subtype.ext
    have hs0 := hI.neg s.2
    have hsq : (forwardScale s s' : ℝ) ^ 2 = s' / s :=
      eq_div_of_mul_eq hs0.ne (hI.coe_forwardScale_sq_mul s s')
    rw [IsSolitonTimes.coe_scaledTime, hsq, div_mul_eq_mul_div, hr, mul_div_cancel_left₀ _ hs0.ne]
  have hfs : S.forward s s' hs = F.sliceCongr hcs ∘ S.psi (forwardScale s s') hc0 hc1 s := by
    funext y
    exact S.forward_eq_psi hs _ hc0 hc1 hcs y
  rw [hfs, ← Measure.map_map (F.sliceCongr hcs).continuous.measurable
      (S.continuous_psi _ hc0 hc1 s).measurable, S.map_psi_kernel,
    map_sliceCongr_kernel F hcs hct _ hst', S.forward_eq_psi ht _ hc0 hc1 hct]

/-- Measure-level kernel transport: `f_* (ν_{·;s} ∘ ρ) = ν_{·;s'} ∘ (f_* ρ)`. -/
theorem map_forward_comp {s t s' t' : I} (hst : s ≤ t) (hst' : s' ≤ t') (hs : s ≤ s')
    (ht : t ≤ t') (hr : (s' : ℝ) * t = s * t') (ρ : Measure (F.Slice t)) :
    (F.kernel s t hst ∘ₘ ρ).map (S.forward s s' hs) =
      F.kernel s' t' hst' ∘ₘ ρ.map (S.forward t t' ht) := by
  rw [Measure.map_comp _ _ (S.measurable_forward hs), ← Measure.deterministic_comp_eq_map
    (S.measurable_forward ht), Measure.comp_assoc, Kernel.comp_deterministic_eq_comap]
  congr 1
  ext1 x
  rw [Kernel.map_apply _ (S.measurable_forward hs), Kernel.comap_apply,
    S.map_forward_kernel hst hst' hs ht hr]

/-! ### Transfer between arbitrary times -/

/-- The time-to-time map `𝒳_r → 𝒳_t` as an equivalence. -/
def forwardEquiv (r t : I) (h : r ≤ t) : F.Slice r ≃ F.Slice t :=
  Equiv.ofBijective (S.forward r t h) ⟨S.forward_injective h, S.forward_surjective h⟩

@[simp] theorem forwardEquiv_apply (h : r ≤ t) (x : F.Slice r) :
    S.forwardEquiv r t h x = S.forward r t h x := rfl

@[simp] theorem forwardEquiv_symm_forward (h : r ≤ t) (x : F.Slice r) :
    (S.forwardEquiv r t h).symm (S.forward r t h x) = x :=
  (S.forwardEquiv r t h).symm_apply_apply x

/-- The transfer `𝒳_t ≃ 𝒳_{t'}` between arbitrary times: through the earlier of the two times,
`f_{m→t'} ∘ f_{m→t}⁻¹` with `m = min t t'`. -/
def transfer (t t' : I) : F.Slice t ≃ F.Slice t' :=
  (S.forwardEquiv (min t t') t (min_le_left t t')).symm.trans
    (S.forwardEquiv (min t t') t' (min_le_right t t'))

/-- The transfer is characterized through any common earlier time. -/
theorem transfer_forward {t' : I} (h : r ≤ t) (h' : r ≤ t') (x : F.Slice r) :
    S.transfer t t' (S.forward r t h x) = S.forward r t' h' x := by
  have hm : r ≤ min t t' := le_min h h'
  rw [← S.forward_forward hm (min_le_left t t'), transfer, Equiv.trans_apply,
    forwardEquiv_symm_forward, forwardEquiv_apply, S.forward_forward]

/-- The cocycle law of the transfers. -/
theorem transfer_transfer (t t' t'' : I) (x : F.Slice t) :
    S.transfer t' t'' (S.transfer t t' x) = S.transfer t t'' x := by
  obtain ⟨m, hmt, hmt', hmt''⟩ : ∃ m, m ≤ t ∧ m ≤ t' ∧ m ≤ t'' :=
    ⟨min t (min t' t''), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨z, rfl⟩ := S.forward_surjective hmt x
  rw [S.transfer_forward hmt hmt', S.transfer_forward hmt' hmt'', S.transfer_forward hmt hmt'']

@[simp] theorem transfer_self (t : I) (x : F.Slice t) : S.transfer t t x = x := by
  conv_lhs => rw [← S.forward_self x]
  rw [S.transfer_forward le_rfl le_rfl, forward_self]

@[simp] theorem transfer_symm_apply (t t' : I) (x : F.Slice t') :
    (S.transfer t t').symm x = S.transfer t' t x := by
  rw [Equiv.symm_apply_eq, transfer_transfer, transfer_self]

/-- Forward in time, the transfer is the time-to-time map. -/
theorem transfer_of_le (h : r ≤ t) (x : F.Slice r) : S.transfer r t x = S.forward r t h x := by
  conv_lhs => rw [← S.forward_self x]
  rw [S.transfer_forward le_rfl h]

/-- The transfers in the scale-free form `√|t| d_{t'}(T x, T y) = √|t'| d_t(x, y)`. -/
theorem solitonScale_mul_dist_transfer (t t' : I) (x y : F.Slice t) :
    (solitonScale t : ℝ) * dist (S.transfer t t' x) (S.transfer t t' y) =
      solitonScale t' * dist x y := by
  obtain ⟨a, rfl⟩ := S.forward_surjective (min_le_left t t') x
  obtain ⟨b, rfl⟩ := S.forward_surjective (min_le_left t t') y
  rw [S.transfer_forward _ (min_le_right t t'), S.transfer_forward _ (min_le_right t t')]
  have hm : (0 : ℝ) < solitonScale (min t t' : I) := solitonScale_pos (hI.neg (min t t').2)
  have h₁ := S.solitonScale_mul_dist_forward (min_le_left t t') a b
  have h₂ := S.solitonScale_mul_dist_forward (min_le_right t t') a b
  apply mul_left_cancel₀ hm.ne'
  linear_combination (solitonScale t : ℝ) * h₂ - (solitonScale t' : ℝ) * h₁

/-- The transfers are Lipschitz with constant `√|t'| / √|t|`. -/
theorem lipschitzWith_transfer (t t' : I) :
    LipschitzWith (solitonScale t' / solitonScale t) (S.transfer t t') := by
  have ht : (0 : ℝ) < solitonScale t := solitonScale_pos (hI.neg t.2)
  refine LipschitzWith.of_dist_le_mul fun x y => le_of_eq ?_
  rw [NNReal.coe_div, div_mul_eq_mul_div, eq_div_iff ht.ne', ← S.solitonScale_mul_dist_transfer]
  ring

theorem continuous_transfer (t t' : I) : Continuous (S.transfer t t') :=
  (S.lipschitzWith_transfer t t').continuous

theorem measurable_transfer (t t' : I) : Measurable (S.transfer t t') :=
  (S.continuous_transfer t t').measurable

/-- **Kernel transport** for transfers of a common ratio: if `s'/s = t'/t`, then
`(T_{s→s'})_* ν_{x;s} = ν_{T_{t→t'}(x); s'}`, in either time direction. -/
theorem map_transfer_kernel {s t s' t' : I} (hst : s ≤ t) (hst' : s' ≤ t')
    (hr : (s' : ℝ) * t = s * t') (x : F.Slice t) :
    (F.kernel s t hst x).map (S.transfer s s') = F.kernel s' t' hst' (S.transfer t t' x) := by
  have hs0 := hI.neg s.2
  have hs'0 := hI.neg s'.2
  have ht0 := hI.neg t.2
  rcases le_total s s' with hs | hs
  · have ht : t ≤ t' := by
      change (t : ℝ) ≤ t'
      have hs' : (s : ℝ) ≤ s' := hs
      nlinarith
    have hfs : ⇑(S.transfer s s') = S.forward s s' hs := funext (S.transfer_of_le hs)
    rw [hfs, S.map_forward_kernel hst hst' hs ht hr, S.transfer_of_le ht]
  · have ht : t' ≤ t := by
      change (t' : ℝ) ≤ t
      have hs' : (s' : ℝ) ≤ s := hs
      nlinarith
    have hk := S.map_forward_kernel hst' hst hs ht hr.symm (S.transfer t t' x)
    rw [← S.transfer_of_le ht, transfer_transfer, transfer_self] at hk
    rw [← hk, Measure.map_map (S.measurable_transfer s s') (S.measurable_forward hs)]
    have hid : ⇑(S.transfer s s') ∘ S.forward s' s hs = id := by
      funext y
      change S.transfer s s' (S.forward s' s hs y) = y
      rw [← S.transfer_of_le hs, transfer_transfer, transfer_self]
    rw [hid, Measure.map_id]

include S in
/-- **Nonempty propagation**: one nonempty slice makes every slice nonempty. -/
theorem nonempty_slice {t₀ : I} (h : Nonempty (F.Slice t₀)) (t : I) : Nonempty (F.Slice t) :=
  h.map (S.transfer t₀ t)

end SelfSimilarity

/-! ### Self-similarities of a metric soliton model -/

namespace SolitonModel

variable {hI : IsSolitonTimes I} {F : MetricFlow.{u} I} {μ : F.ConjugateHeatFlow}
  {X : Type v} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (M : SolitonModel hI F μ X)

/-- The maps of the model's flow isometries are the model's `ψ_λ`. -/
theorem rescalingPsi_psiFlowIsometry (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I)
    (x : F.Slice t) :
    rescalingPsi hI (fun c _ hc1 => M.psiFlowIsometry c hc1) c hc0 hc1 t x =
      M.psi c hc0 hc1 t x := by
  have : NeZero c := ⟨hc0.ne'⟩
  apply M.phi_injective
  exact (M.phi_sliceCongr _ _).trans ((M.phi_transfer (parabolicPreTime (parabolicPostTime t))
    ⟨_, hI.parabolicTimes_subset c hc1 (parabolicPostTime (c := c) (t₀ := 0) t).2⟩
    (F.sliceCongr (parabolicPreTime_postTime (c := c) (t₀ := 0) t).symm x)).trans
    ((M.phi_sliceCongr _ _).trans (M.phi_psi c hc0 hc1 t x).symm))

/-- **The self-similarities of a metric soliton** (forward Proposition 3.43 (a) and (b)), as the
input structure of the reverse direction. -/
def selfSimilarity : SelfSimilarity hI F where
  iso c _ hc1 := M.psiFlowIsometry c hc1
  comp c₁ c₂ h₁0 h₁1 h₂0 h₂1 t x := by
    simp only [M.rescalingPsi_psiFlowIsometry]
    exact M.psi_comp c₁ c₂ h₁0 h₁1 h₂0 h₂1 t x

@[simp] theorem selfSimilarity_psi (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : I)
    (x : F.Slice t) : M.selfSimilarity.psi c hc0 hc1 t x = M.psi c hc0 hc1 t x :=
  M.rescalingPsi_psiFlowIsometry c hc0 hc1 t x

end SolitonModel

end MetricFlow

end Bamler
