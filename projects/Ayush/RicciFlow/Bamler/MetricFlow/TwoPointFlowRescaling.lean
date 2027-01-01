/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TwoPointFlow
import RicciFlow.Bamler.MetricFlow.FlowIsometry
import RicciFlow.Bamler.MetricFlow.ParabolicRescaling

/-!
# Parabolic rescalings of the two-point flow

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Example 3.50:
"Any two flows `X_{C,D₁}, X_{C,D₂}` are parabolic rescalings of one another."

For `c > 0` and any time shift `t₀`, the parabolic rescaling of `X_{C,D}` over `I` (distances
multiplied by `c`, times `t ↦ c² t + t₀`, journal Lemma 3.4 as formalized in
`MetricFlow.parabolicRescale`) is flow isometric to `X_{C,cD}` over the rescaled times
(`MetricFlow.twoPointParabolicRescaleIso`). The slice isometry is multiplication by `c`. With
`c = D₂ / D₁` this is the source's statement.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace Bamler.TwoPointFlow

variable {C D : ℝ}

/-- Multiplication by `c`, from the `c`-rescaled slice of `X_{C,D}` onto the slice of
`X_{C,cD}`. -/
def scaleIso (c : ℝ≥0) [NeZero c] (D : ℝ) : ScaledMetric c (Slice D) ≃ᵢ Slice ((c : ℝ) * D) where
  toFun x := ⟨c * (x.val : ℝ), by
    rcases x.val.2 with h | h
    · left; change (c : ℝ) * x.val = -((c : ℝ) * D / 2); rw [h]; ring
    · right; change (c : ℝ) * x.val = (c : ℝ) * D / 2; rw [h]; ring⟩
  invFun y := ScaledMetric.mk ⟨(y : ℝ) / c, by
    have hc : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne c)
    rcases y.2 with h | h
    · left; change (y : ℝ) / c = -(D / 2); rw [h]; field_simp
    · right; change (y : ℝ) / c = D / 2; rw [h]; field_simp⟩
  left_inv x := by
    have hc : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne c)
    ext
    simp [mul_div_cancel_left₀ _ hc]
  right_inv y := by
    have hc : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne c)
    ext
    simp [mul_div_cancel₀ _ hc]
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    rw [ScaledMetric.dist_def, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
      ← mul_sub, abs_mul, NNReal.abs_eq]

@[simp] theorem coe_scaleIso (c : ℝ≥0) [NeZero c] (x : ScaledMetric c (Slice D)) :
    ((scaleIso c D x : Slice ((c : ℝ) * D)) : ℝ) = c * (x.val : ℝ) := rfl

theorem scaleIso_swap (c : ℝ≥0) [NeZero c] (x : Slice D) :
    scaleIso c D (ScaledMetric.mk (swap x)) = swap (scaleIso c D (ScaledMetric.mk x)) :=
  Subtype.ext (by simp)

/-- The kernel weights are invariant under parabolic rescaling: `p_{C,cD}(c² τ) = p_{C,D}(τ)`. -/
theorem weight_scale {c : ℝ} (hc : c ≠ 0) (τ : ℝ) :
    weight C (c * D) (c ^ 2 * τ) = weight C D τ := by
  rcases eq_or_ne D 0 with rfl | hD
  · simp [weight]
  · simp only [weight]
    congr 3
    field_simp

/-- The rescaled kernel of `X_{C,D}` is the kernel of `X_{C,cD}`. -/
theorem map_kernel_scale (c : ℝ≥0) [NeZero c] (τ : ℝ) (x : Slice D) :
    ((kernel C D τ x).map ScaledMetric.mk).map (scaleIso c D) =
      kernel C ((c : ℝ) * D) ((c : ℝ) ^ 2 * τ) (scaleIso c D (ScaledMetric.mk x)) := by
  have hc : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne c)
  have hm : Measurable (scaleIso c D) := (scaleIso c D).continuous.measurable
  rw [Measure.map_map hm ScaledMetric.measurable_mk, kernel_apply, kernel_apply,
    Measure.map_add _ _ (hm.comp ScaledMetric.measurable_mk), Measure.map_smul,
    Measure.map_smul, Measure.map_dirac' (hm.comp ScaledMetric.measurable_mk),
    Measure.map_dirac' (hm.comp ScaledMetric.measurable_mk), weight_scale hc]
  · simp only [Function.comp_apply, scaleIso_swap]
  all_goals exact (hm.comp ScaledMetric.measurable_mk).aemeasurable

/-- A positive rescaling of a positive separation is positive. -/
private theorem coe_mul_pos {c : ℝ≥0} [NeZero c] (hD : 0 < D) : 0 < (c : ℝ) * D :=
  mul_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne c))) hD

end Bamler.TwoPointFlow

namespace Bamler.MetricFlow

open TwoPointFlow

variable {C D : ℝ} {I : Set ℝ}

/-- The source's "any two flows `X_{C,D₁}, X_{C,D₂}` are parabolic rescalings of one another":
rescaling `X_{C,D}` by `c > 0` with any time shift `t₀` gives `X_{C,cD}` up to flow isometry. -/
def twoPointParabolicRescaleIso (hC : ConstantCondition C) (hD : 0 < D) (c : ℝ≥0) [NeZero c]
    (t₀ : ℝ) :
    FlowIsometry ((twoPoint C D hC hD I).parabolicRescale c t₀)
      (twoPoint C ((c : ℝ) * D) hC (coe_mul_pos hD) (parabolicTimes I c t₀)) where
  slice _ := scaleIso c D
  map_kernel s t hst x := by
    have h := (twoPoint C D hC hD I).parabolicRescale_kernel_apply c t₀ hst x.val
    change ((twoPoint C D hC hD I).parabolicRescale c t₀).kernel s t hst x = _ at h
    rw [h]
    change ((TwoPointFlow.kernel C D _ x.val).map ScaledMetric.mk).map (scaleIso c D) =
      TwoPointFlow.kernel C ((c : ℝ) * D) ((t : ℝ) - s) (scaleIso c D x)
    rw [map_kernel_scale, ← sub_parabolicTimes]
    rfl

/-- The rescaling of `X_{C,D₁}` by `c` is `X_{C,D₂}` whenever `c D₁ = D₂`. -/
def twoPointParabolicRescaleIsoOfEq (hC : ConstantCondition C) {D₁ D₂ : ℝ} (hD₁ : 0 < D₁)
    (hD₂ : 0 < D₂) (c : ℝ≥0) [NeZero c] (hc : (c : ℝ) * D₁ = D₂) (t₀ : ℝ) :
    FlowIsometry ((twoPoint C D₁ hC hD₁ I).parabolicRescale c t₀)
      (twoPoint C D₂ hC hD₂ (parabolicTimes I c t₀)) := by
  subst hc
  exact twoPointParabolicRescaleIso hC hD₁ c t₀

/-- Any two flows `X_{C,D₁}, X_{C,D₂}` are parabolic rescalings of one another: rescaling by
`c = D₂ / D₁` (with any time shift `t₀`) carries `X_{C,D₁}` to `X_{C,D₂}` up to flow isometry. -/
theorem twoPoint_isParabolicRescaling (hC : ConstantCondition C) {D₁ D₂ : ℝ} (hD₁ : 0 < D₁)
    (hD₂ : 0 < D₂) (t₀ : ℝ) :
    ∃ (c : ℝ≥0) (hc : NeZero c), (c : ℝ) * D₁ = D₂ ∧
      Nonempty (FlowIsometry (@parabolicRescale I (twoPoint C D₁ hC hD₁ I) c hc t₀)
        (twoPoint C D₂ hC hD₂ (parabolicTimes I c t₀))) := by
  have hpos : 0 < D₂ / D₁ := div_pos hD₂ hD₁
  let c : ℝ≥0 := ⟨D₂ / D₁, hpos.le⟩
  have hc : NeZero c := ⟨fun h => hpos.ne' (congrArg Subtype.val h)⟩
  have heq : (c : ℝ) * D₁ = D₂ := by
    change D₂ / D₁ * D₁ = D₂
    field_simp
  exact ⟨c, hc, heq, ⟨twoPointParabolicRescaleIsoOfEq hC hD₁ hD₂ c heq t₀⟩⟩

end Bamler.MetricFlow
