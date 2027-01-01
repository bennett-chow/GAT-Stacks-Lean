/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTerminalSampling

/-! # One weighted average for the simultaneous tensor estimates -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

/-- One time controls both a bounded and a vanishing action.
The extra lag in the weight keeps it positive even at zero defect. -/
def nativeWeightedTimeContract : Prop :=
  ∀ (T l C : ℝ) (R H A : ℝ → ℝ) (good : Set ℝ),
    let I := Ioc (T - 1 / 16 * l) (T - 1 / 32 * l)
    let b := l + (∫ t in I, H t) + l * ∫ t in I, A t
    0 < l → IntegrableOn R I → IntegrableOn H I → IntegrableOn A I →
    (∀ᵐ t ∂volume.restrict I, 0 ≤ R t ∧ 0 ≤ H t ∧ 0 ≤ A t ∧ t ∈ good) →
    l * (∫ t in I, R t) ≤ C →
    ∃ q ∈ Icc (l / 32) (l / 16), T - q ∈ good ∧
      q ^ 2 * R (T - q) ≤ 32 * (C + 1) ∧
      q * H (T - q) + q ^ 2 * A (T - q) ≤ 32 * (C + 1) * b

private lemma below_budget (T l c : ℝ) (f : ℝ → ℝ) (good : Set ℝ)
    (hl : 0 < l) (hf : IntegrableOn f (Ioc (T - 1 / 16 * l) (T - 1 / 32 * l)))
    (hg : ∀ᵐ t ∂volume.restrict (Ioc (T - 1 / 16 * l) (T - 1 / 32 * l)), t ∈ good)
    (hb : (∫ t in Ioc (T - 1 / 16 * l) (T - 1 / 32 * l), f t) < c) :
    ∃ t ∈ Ioc (T - 1 / 16 * l) (T - 1 / 32 * l), t ∈ good ∧ l * f t ≤ 32 * c := by
  let I := Ioc (T - 1 / 16 * l) (T - 1 / 32 * l)
  have hm : volume.real I = l / 32 := by
    unfold I
    rw [Real.volume_real_Ioc_of_le (by linarith only [hl])]
    ring
  by_contra! h
  have he : ∀ᵐ t ∂volume.restrict I, 32 * c / l ≤ f t := by
    filter_upwards [hg, ae_restrict_mem measurableSet_Ioc] with t ht ht'
    exact (div_le_iff₀' hl).mpr (h t ht' ht).le
  have hle := integral_mono_ae (integrable_const _) hf he
  rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def,
    hm, smul_eq_mul] at hle
  apply hb.not_ge
  exact (show c = l / 32 * (32 * c / l) by field_simp).le.trans hle

/-- Weight only the Ricci term by the positive error budget. This gives
a single admissible physical clock even if both small actions vanish. -/
theorem native_weighted_time : nativeWeightedTimeContract := by
  intro T l C R H A good I b hl hr hh ha hg hc
  have hb : 0 < b := by
    have h₁ := integral_nonneg_of_ae (hg.mono fun _ h => h.2.1)
    have h₂ := integral_nonneg_of_ae (hg.mono fun _ h => h.2.2.1)
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hl h₁) (mul_nonneg hl.le h₂)
  let f := fun t => b * l * R t + H t + l * A t
  have h₁ : IntegrableOn (fun t => b * l * R t) I := hr.const_mul _
  have h₂ : IntegrableOn (fun t => l * A t) I := ha.const_mul _
  have h₃ : IntegrableOn (fun t => b * l * R t + H t) I := h₁.add hh
  have hf : IntegrableOn f I := h₃.add h₂
  have hcost : (∫ t in I, f t) < (C + 1) * b := by
    unfold f
    rw [integral_add h₃ h₂, integral_add h₁ hh, integral_const_mul,
      integral_const_mul]
    have h := mul_le_mul_of_nonneg_left hc hb.le
    linarith only [h, hl, show b = l + (∫ t in I, H t) + l * ∫ t in I, A t from rfl]
  let G := {t | 0 ≤ R t ∧ 0 ≤ H t ∧ 0 ≤ A t ∧ t ∈ good}
  obtain ⟨t, ht, ⟨hr', hh', ha', hgood⟩, hle⟩ :=
    below_budget T l ((C + 1) * b) f G hl hf hg hcost
  let q := T - t
  have hq : q ∈ Icc (l / 32) (l / 16) :=
    ⟨by unfold q; linarith only [ht.2], by unfold q; linarith only [ht.1]⟩
  have hql : q ≤ l := by linarith only [hq.2, hl]
  have hq' : q ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by linarith only [hl, hq.1]) hql 2
  refine ⟨q, hq, ?_⟩
  rw [show T - q = t from sub_sub_cancel T t]
  unfold f at hle
  refine ⟨hgood, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_right hq' hr').trans ?_
    apply le_of_mul_le_mul_right _ hb
    linarith only [hle, mul_nonneg hl.le hh', mul_nonneg (sq_nonneg l) ha']
  · refine (add_le_add (mul_le_mul_of_nonneg_right hql hh')
      (mul_le_mul_of_nonneg_right hq' ha')).trans ?_
    linarith only [hle, mul_nonneg (mul_nonneg hb.le (sq_nonneg l)) hr']

end DifferentialGeometry.PDE.RicciFlow
end
