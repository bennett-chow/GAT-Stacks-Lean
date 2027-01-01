/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTimeAction
import OriginalDirichletEnergyLimitSources

/-! # Weighted second energy for the scalar Dirichlet heat -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow

/-- Y, E, Z and H denote the scalar square, gradient, Laplacian square and Hermitian
energies. U is the scalar curvature term and W is the integrated metric variation.
C is the integral of the curvature cost R²/2 + |Ric|². -/
def nativeKilledEnergyContract : Prop :=
  ∀ (s c K V B : ℝ) (Y E Z H U W C : ℝ → ℝ), s < c → 0 ≤ K → 0 ≤ V →
    let ν := volume.restrict (Ioo s c)
    Integrable Y ν → Integrable E ν → Integrable Z ν → Integrable U ν →
    Integrable W ν → Integrable C ν → AEStronglyMeasurable H ν →
    (∀ᵐ t ∂ν, 0 ≤ Y t ∧ Y t ≤ V * B ^ 2 ∧ -K * Y t ≤ U t ∧ 0 ≤ E t ∧
      0 ≤ H t ∧ 2 * H t ≤ Z t ∧ 0 ≤ C t ∧ W t ≤ Z t + B ^ 2 * C t) →
    nativeInteriorDissipation s c Y (fun t => 2 * E t + U t) →
    nativeInteriorDissipation s c E (fun t => 2 * Z t - W t) →
    let A := (1 + K * (c - s)) * (V * B ^ 2) / 2
    let D := A + (c - s) * B ^ 2 * ∫ t, C t ∂ν
    (∫ t, E t ∂ν) ≤ A ∧ Integrable H ν ∧ (∫ t, (t - s) * Z t ∂ν) ≤ D ∧
    ∀ a b : ℝ, s < a → a < b → b < c →
      2 * (∫ t in Icc a b, H t) ≤ (∫ t in Icc a b, Z t) ∧
      (∫ t in Icc a b, Z t) ≤ D / (a - s)

open private continuous_product from RicciFlow.Geometry.Flow.RicciFlow.NativeTimeAction

/-- First control the unweighted gradient. The time-weighted second identity then
needs only the integrated curvature cost and the same gradient estimate. -/
theorem native_killed_energy : nativeKilledEnergyContract := by
  intro s c K V B Y E Z H U W C hsc hk hv ν hy he hz hu hw hc hm hp hY hE A D
  have h₁ := (native_time_action s c Y (fun t => 2 * E t + U t) hsc hy
    ((he.const_mul 2).add hu)
    (hp.mono fun _ h => h.1) hY).2 (V * B ^ 2) (by positivity) (hp.mono fun _ h => h.2.1)
  have h₂ := (native_time_action s c E (fun t => 2 * Z t - W t) hsc he
    ((hz.const_mul 2).sub hw)
    (hp.mono fun _ h => h.2.2.2.1) hE).1
  have hA : (∫ t, E t ∂ν) ≤ A := by
    have hu' : (∫ _ : ℝ, -K * (V * B ^ 2) ∂ν) ≤ ∫ t, U t ∂ν := by
      refine integral_mono_ae (integrable_const _) hu ?_
      filter_upwards [hp] with t ht
      exact (mul_le_mul_of_nonpos_left ht.2.1 (neg_nonpos.mpr hk)).trans ht.2.2.1
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hsc.le), smul_eq_mul] at hu'
    rw [integral_add (he.const_mul 2) hu, integral_const_mul] at h₁
    unfold A
    linarith only [hu', h₁]
  have hh : Integrable H ν := by
    refine hz.mono' hm ?_
    filter_upwards [hp] with t ht
    obtain ⟨_, _, _, _, h, h', _⟩ := ht
    rw [Real.norm_eq_abs, abs_of_nonneg h]
    linarith only [h, h']
  have ht : Continuous (fun t : ℝ => t - s) := continuous_id.sub continuous_const
  have hZ := continuous_product ht hz
  have hD : (∫ t, (t - s) * Z t ∂ν) ≤ D := by
    have hi : Integrable (fun t => (t - s) * (2 * Z t - W t)) ν :=
      continuous_product ht ((hz.const_mul 2).sub hw)
    have hh' : (∫ t, (t - s) * Z t ∂ν) ≤
        ∫ t, (t - s) * (2 * Z t - W t) + (c - s) * B ^ 2 * C t ∂ν := by
      refine integral_mono_ae hZ (hi.add (hc.const_mul _)) ?_
      filter_upwards [hp, ae_restrict_mem measurableSet_Ioo] with t ht' hmem
      obtain ⟨_, _, _, _, _, _, hn, h⟩ := ht'
      have h₃ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hmem.1.le)
      have h₄ := mul_le_mul_of_nonneg_right (sub_le_sub_right hmem.2.le s)
        (mul_nonneg (sq_nonneg B) hn)
      linarith only [h₃, h₄]
    rw [integral_add hi (hc.const_mul _), integral_const_mul] at hh'
    exact hh'.trans (add_le_add_left (h₂.trans hA) _)
  refine ⟨hA, hh, hD, ?_⟩
  intro a b ha _hab hb
  have hs : Icc a b ⊆ Ioo s c := fun _ h => ⟨ha.trans_le h.1, h.2.trans_lt hb⟩
  have hμ : volume.restrict (Icc a b) ≤ ν := Measure.restrict_mono hs le_rfl
  have hn : ∀ᵐ t ∂ν, 0 ≤ Z t := by
    filter_upwards [hp] with t ht'
    exact (mul_nonneg zero_le_two ht'.2.2.2.2.1).trans ht'.2.2.2.2.2.1
  constructor
  · rw [← integral_const_mul]
    exact integral_mono_ae ((hh.mono_measure hμ).const_mul _) (hz.mono_measure hμ)
      (ae_mono hμ (hp.mono fun _ h => h.2.2.2.2.2.1))
  rw [le_div_iff₀ (sub_pos.mpr ha), mul_comm, ← integral_const_mul]
  refine le_trans ?_ hD
  refine le_trans ?_ (setIntegral_mono_set hZ ?_ (Eventually.of_forall hs))
  · refine integral_mono_ae ((hz.mono_measure hμ).const_mul _) (hZ.mono_measure hμ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_mono hμ hn] with t h hl
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right h.1 s) hl
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hn] with t h hl
  exact mul_nonneg (sub_nonneg.mpr h.1.le) hl

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_killed_energy))

end DifferentialGeometry.PDE.RicciFlow
end
