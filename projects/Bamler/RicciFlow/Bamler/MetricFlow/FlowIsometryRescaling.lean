/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowIsometry
import RicciFlow.Bamler.MetricFlow.ParabolicRescaling

/-!
# Parabolic rescaling as flow isometries

Two consequences of the parabolic rescaling of journal Lemma 3.4 become flow isometries
(journal Definition 3.7) once the time sets are matched explicitly:
- the rescaling with factor one and no shift is isometric to the original flow;
- rescaling twice is isometric to one rescaling by the product of the factors, with the
  composite shift.

In both cases the new time sets equal the old ones only propositionally. The original time of a
new time equals the expected time only up to a proof, so the isometries use the time
relabelling `MetricFlow.sliceCongr`, an isometric equivalence between slices at equal times.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

universe u

noncomputable section

namespace Bamler.MetricFlow

variable {I : Set ℝ}

/-- The slices of a flow at two equal times are isometric by relabelling. -/
def sliceCongr (F : MetricFlow.{u} I) {s t : I} (h : s = t) : F.Slice s ≃ᵢ F.Slice t := by
  subst h
  exact IsometryEquiv.refl _

@[simp] theorem sliceCongr_rfl (F : MetricFlow.{u} I) (t : I) :
    F.sliceCongr (rfl : t = t) = IsometryEquiv.refl _ := rfl

/-- Time relabelling transports conjugate heat kernels. -/
theorem map_sliceCongr_kernel (F : MetricFlow.{u} I) {s s' t t' : I} (hs : s = s') (ht : t = t')
    (hst : s ≤ t) (hst' : s' ≤ t') (x : F.Slice t) :
    (F.kernel s t hst x).map (F.sliceCongr hs) = F.kernel s' t' hst' (F.sliceCongr ht x) := by
  subst hs
  subst ht
  change (F.kernel s t hst x).map id = F.kernel s t hst' x
  rw [Measure.map_id]

/-- Rescaling by one with no shift has the original times, as a subset statement. -/
theorem subset_parabolicTimes_one_zero (I : Set ℝ) : I ⊆ parabolicTimes I 1 0 :=
  (parabolicTimes_one_zero I).symm.subset

private theorem parabolicPreTime_one_zero (t : I) :
    t = parabolicPreTime (⟨t, subset_parabolicTimes_one_zero I t.2⟩ :
      parabolicTimes I 1 0) := by
  apply Subtype.ext
  simp

/-- The rescaling with factor one and no shift is isometric to the original flow, after matching
the time sets. -/
def parabolicRescaleOneZeroIso (F : MetricFlow.{u} I) :
    FlowIsometry F ((F.parabolicRescale 1 0).restrict (subset_parabolicTimes_one_zero I)) where
  slice t := (F.sliceCongr (parabolicPreTime_one_zero t)).trans (ScaledMetric.isometryEquivOne _)
  map_kernel s t hst x := by
    change (F.kernel s t hst x).map (ScaledMetric.mk ∘ F.sliceCongr (parabolicPreTime_one_zero s)) =
      (F.parabolicRescale 1 0).kernel _ _ hst
        (F.parabolicRescaleEquiv 1 0 _ (F.sliceCongr (parabolicPreTime_one_zero t) x))
    rw [parabolicRescale_kernel_apply, ← Measure.map_map ScaledMetric.measurable_mk
      (F.sliceCongr _).continuous.measurable, map_sliceCongr_kernel F _ _ hst]
    rfl

/-- Rescaling twice gives the times of one rescaling by the product of the factors, as a subset
statement. -/
theorem subset_parabolicTimes_comp (I : Set ℝ) (c₁ c₂ : ℝ≥0) [NeZero c₁] [NeZero c₂]
    (t₁ t₂ : ℝ) :
    parabolicTimes (parabolicTimes I c₁ t₁) c₂ t₂ ⊆
      parabolicTimes I (c₂ * c₁) ((c₂ : ℝ) ^ 2 * t₁ + t₂) :=
  (parabolicTimes_parabolicTimes I c₁ c₂ t₁ t₂).subset

private theorem parabolicPreTime_comp {c₁ c₂ : ℝ≥0} [NeZero c₁] [NeZero c₂] {t₁ t₂ : ℝ}
    (t : parabolicTimes (parabolicTimes I c₁ t₁) c₂ t₂) :
    parabolicPreTime (parabolicPreTime t) =
      parabolicPreTime (⟨t, subset_parabolicTimes_comp I c₁ c₂ t₁ t₂ t.2⟩ :
        parabolicTimes I (c₂ * c₁) ((c₂ : ℝ) ^ 2 * t₁ + t₂)) := by
  apply Subtype.ext
  rw [coe_parabolicPreTime_parabolicPreTime, coe_parabolicPreTime, NNReal.coe_mul]

/-- Rescaling twice is isometric to one rescaling by the product of the factors with the
composite shift, after matching the time sets. -/
def parabolicRescaleCompIso (F : MetricFlow.{u} I) (c₁ c₂ : ℝ≥0) [NeZero c₁] [NeZero c₂]
    (t₁ t₂ : ℝ) :
    FlowIsometry ((F.parabolicRescale c₁ t₁).parabolicRescale c₂ t₂)
      ((F.parabolicRescale (c₂ * c₁) ((c₂ : ℝ) ^ 2 * t₁ + t₂)).restrict
        (subset_parabolicTimes_comp I c₁ c₂ t₁ t₂)) where
  slice t := (ScaledMetric.isometryEquivMul c₁ c₂ _).trans
    (ScaledMetric.congr _ (F.sliceCongr (parabolicPreTime_comp t)))
  map_kernel s t hst x := by
    obtain ⟨x, rfl⟩ := ((F.parabolicRescale c₁ t₁).parabolicRescaleEquiv c₂ t₂ t).surjective x
    obtain ⟨x, rfl⟩ := (F.parabolicRescaleEquiv c₁ t₁ _).surjective x
    have hm₁ : Measurable (((F.parabolicRescale c₁ t₁).parabolicRescaleEquiv c₂ t₂ s) ∘
        (F.parabolicRescaleEquiv c₁ t₁ (parabolicPreTime s))) :=
      (MeasurableEquiv.measurable _).comp (MeasurableEquiv.measurable _)
    rw [parabolicRescale_parabolicRescale_kernel_apply]
    erw [Measure.map_map ((ScaledMetric.isometryEquivMul c₁ c₂ _).trans
      (ScaledMetric.congr _ (F.sliceCongr (parabolicPreTime_comp s)))).continuous.measurable hm₁]
    change _ = (F.parabolicRescale (c₂ * c₁) ((c₂ : ℝ) ^ 2 * t₁ + t₂)).kernel _ _ hst
      (F.parabolicRescaleEquiv _ _ _ (F.sliceCongr (parabolicPreTime_comp t) x))
    rw [parabolicRescale_kernel_apply, ← map_sliceCongr_kernel F (parabolicPreTime_comp s)
      (parabolicPreTime_comp t), Measure.map_map (MeasurableEquiv.measurable _)
      (F.sliceCongr _).continuous.measurable]
    rfl

end Bamler.MetricFlow

end
