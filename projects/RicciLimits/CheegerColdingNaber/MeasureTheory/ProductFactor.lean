/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.DirectionalProduct
import CheegerColdingNaber.MeasureTheory.L2ProductGrowth

/-! Canonical transverse normalization, regularity and growth for the actual product measure.
The unit-strip witness is retained so no regularity is inferred for an arbitrary factor.
Application: CC I Proposition1.35 and CN15 Claim6, published pp1130--1132. -/

noncomputable section
open Set Metric MeasureTheory WithLp Filter
open scoped ENNReal NNReal Topology
namespace MeasureTheory.Measure
variable {Y : Type*} [MetricSpace Y] [ProperSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

omit [MetricSpace Y] [ProperSpace Y] [BorelSpace Y] in
private theorem unit_strip_marginal_apply (ρ : Measure (ℝ × Y))
    {S : Set Y} (hS : MeasurableSet S) :
    ((ρ.restrict (Ioc (0 : ℝ) 1 ×ˢ univ)).map Prod.snd) S =
      ρ (Ioc (0 : ℝ) 1 ×ˢ S) := by
  rw [Measure.map_apply measurable_snd hS, Measure.restrict_apply (measurable_snd hS)]
  congr 1
  ext x
  simp [and_comm]

/-- The canonical unit-strip marginal of a measure finite on compact sets is locally finite. -/
theorem isLocallyFiniteMeasure_unit_strip_marginal (ρ : Measure (ℝ × Y))
    [IsFiniteMeasureOnCompacts ρ] :
    IsLocallyFiniteMeasure ((ρ.restrict (Ioc (0 : ℝ) 1 ×ˢ univ)).map Prod.snd) := by
  let ν := (ρ.restrict (Ioc (0 : ℝ) 1 ×ˢ univ)).map Prod.snd
  let : IsFiniteMeasureOnCompacts ν := ⟨fun K hK => by
    rw [show ν = (ρ.restrict (Ioc (0 : ℝ) 1 ×ˢ univ)).map Prod.snd from rfl,
      unit_strip_marginal_apply ρ hK.measurableSet]
    exact (measure_mono (prod_mono_left Ioc_subset_Icc_self)).trans_lt
      (isCompact_Icc.prod hK).measure_lt_top⟩
  exact inferInstance

omit [ProperSpace Y] in
/-- Full support of the ambient measure gives full support of its unit-strip marginal. -/
theorem isOpenPosMeasure_unit_strip_marginal (ρ : Measure (ℝ × Y))
    [IsOpenPosMeasure ρ] :
    IsOpenPosMeasure ((ρ.restrict (Ioc (0 : ℝ) 1 ×ˢ univ)).map Prod.snd) := by
  refine ⟨fun U hU hne => ?_⟩
  rw [unit_strip_marginal_apply ρ hU.measurableSet]
  apply ne_of_gt
  exact ((isOpen_Ioo.prod hU).measure_pos ρ
    ((nonempty_Ioo.mpr (by norm_num : (0 : ℝ) < 1)).prod hne)).trans_le
      (measure_mono (prod_mono_left Ioo_subset_Ioc_self))

/-- Horizontal closed-ball invariance gives the product identity with the explicit unit-strip
marginal. -/
theorem l2Product_eq_volume_prod_unit_strip_of_translated_closedBall
    [Nonempty Y]
    [MeasurableSpace (WithLp 2 (ℝ × Y))] [BorelSpace (WithLp 2 (ℝ × Y))]
    (μ : Measure (WithLp 2 (ℝ × Y))) [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    (hball : ∀ t : ℝ, ∀ x : WithLp 2 (ℝ × Y), ∀ r : ℝ, 0 < r →
      μ (closedBall (toLp 2 (x.fst + t, x.snd)) r) = μ (closedBall x r)) :
    μ.map (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y) =
      volume.prod (((μ.map (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y)).restrict
        (Ioc (0 : ℝ) 1 ×ˢ univ)).map Prod.snd) := by
  let h := homeomorphProd (2 : ℝ≥0∞) ℝ Y
  let ρ : Measure (ℝ × Y) := μ.map h
  let : IsFiniteMeasureOnCompacts ρ := IsFiniteMeasureOnCompacts.map μ h
  have hinv (t : ℝ) : ρ.map (fun x : ℝ × Y => (t + x.1, x.2)) = ρ := by
    let e : WithLp 2 (ℝ × Y) ≃ᵢ WithLp 2 (ℝ × Y) :=
      (IsometryEquiv.vaddConst t).withLpProdCongr 2 (IsometryEquiv.refl Y)
    have he : μ.map e = μ := map_isometryEquiv_eq_of_closedBall μ e (by
      intro x r hr
      exact hball t x r hr)
    change (μ.map h).map (fun x : ℝ × Y => (t + x.1, x.2)) = μ.map h
    rw [Measure.map_map (by fun_prop) h.continuous.measurable]
    have hc : (fun x : ℝ × Y => (t + x.1, x.2)) ∘ h = h ∘ e := by
      funext x
      change (t + x.fst, x.snd) = (x.fst + t, x.snd)
      rw [add_comm t]
    rw [hc, ← Measure.map_map h.continuous.measurable e.continuous.measurable, he]
  exact eq_volume_prod_of_translation_invariant ρ hinv

/-- The factor produced by horizontal closed-ball invariance is locally finite and preserves
full support. -/
theorem l2Product_exists_locallyFinite_factor_of_translated_closedBall
    [Nonempty Y]
    [MeasurableSpace (WithLp 2 (ℝ × Y))] [BorelSpace (WithLp 2 (ℝ × Y))]
    (μ : Measure (WithLp 2 (ℝ × Y))) [IsLocallyFiniteMeasure μ] [IsUnifLocDoublingMeasure μ]
    (hball : ∀ t : ℝ, ∀ x : WithLp 2 (ℝ × Y), ∀ r : ℝ, 0 < r →
      μ (closedBall (toLp 2 (x.fst + t, x.snd)) r) = μ (closedBall x r)) :
    ∃ ν : Measure Y, IsLocallyFiniteMeasure ν ∧
      μ.map (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y) = volume.prod ν ∧
      (IsOpenPosMeasure μ → IsOpenPosMeasure ν) := by
  let h := homeomorphProd (2 : ℝ≥0∞) ℝ Y
  let ρ := μ.map h
  let ν := (ρ.restrict (Ioc (0 : ℝ) 1 ×ˢ univ)).map Prod.snd
  let : IsFiniteMeasureOnCompacts ρ := IsFiniteMeasureOnCompacts.map μ h
  refine ⟨ν, isLocallyFiniteMeasure_unit_strip_marginal ρ,
    l2Product_eq_volume_prod_unit_strip_of_translated_closedBall μ hball, ?_⟩
  intro hpos
  let : IsOpenPosMeasure μ := hpos
  let : IsOpenPosMeasure ρ := h.continuous.isOpenPosMeasure_map h.surjective
  exact isOpenPosMeasure_unit_strip_marginal ρ

/-- Ambient directional comparison gives relative transverse growth without dividing by
transverse mass. -/
theorem transverse_closedBall_power_comparison
    [MeasurableSpace (WithLp 2 (ℝ × Y))] [BorelSpace (WithLp 2 (ℝ × Y))]
    (μ : Measure (WithLp 2 (ℝ × Y))) [IsLocallyFiniteMeasure μ]
    (ν : Measure Y) [SFinite ν]
    (hprod : μ.map (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y) = volume.prod ν)
    (n : ℕ) (hn : 0 < n)
    (hcmp : ∀ (p : WithLp 2 (ℝ × Y)) (a b c d : ℝ) (U : Set (WithLp 2 (ℝ × Y))),
      0 ≤ a → a ≤ b → b ≤ c → c ≤ d → IsOpen U →
      (∀ z ∈ U, c < dist p z ∧ dist p z ≤ d) →
      μ U * ENNReal.ofReal (b ^ n - a ^ n) ≤ ENNReal.ofReal (d ^ n - c ^ n) *
        μ {x | a < dist p x ∧ dist p x ≤ b ∧
          ∃ z ∈ U, dist p x + dist x z = dist p z})
    (y : Y) (r R : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
    ν (closedBall y R) ≤
      ENNReal.ofReal ((2 * R / r) ^ n * (r / R)) * ν (closedBall y r) := by
  have hR : 0 < R := hr.trans_le hrR
  have hamb := closedBall_power_comparison_of_directional_comparison μ n hn hcmp
    (toLp 2 (0, y)) r (2 * R) hr (by linarith)
  have hball (t : ℝ) : (volume.prod ν)
      ((toLp 2 : ℝ × Y → WithLp 2 (ℝ × Y)) ⁻¹' closedBall (toLp 2 (0, y)) t) =
      μ (closedBall (toLp 2 (0, y)) t) := by
    have hemb : MeasurableEmbedding (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y) :=
      (homeomorphProd (2 : ℝ≥0∞) ℝ Y).measurableEmbedding
    rw [← hprod, hemb.map_apply]
    congr 1
  have H := closedBall_measure_growth_of_L2_product ν y hR hr.le
    (C := ENNReal.ofReal ((2 * R / r) ^ n)) (by simpa only [hball] using hamb)
  rw [← ENNReal.ofReal_mul (by positivity)] at H
  exact H

/-- Directional comparison produces a locally finite transverse factor, preserving full support. -/
theorem l2Product_exists_locallyFinite_factor_of_directional_comparison
    [Nonempty Y]
    [MeasurableSpace (WithLp 2 (ℝ × Y))] [BorelSpace (WithLp 2 (ℝ × Y))]
    (μ : Measure (WithLp 2 (ℝ × Y))) [IsLocallyFiniteMeasure μ] (n : ℕ) (hn : 0 < n)
    (hcmp : ∀ (p : WithLp 2 (ℝ × Y)) (a b c d : ℝ) (U : Set (WithLp 2 (ℝ × Y))),
      0 ≤ a → a ≤ b → b ≤ c → c ≤ d → IsOpen U →
      (∀ z ∈ U, c < dist p z ∧ dist p z ≤ d) →
      μ U * ENNReal.ofReal (b ^ n - a ^ n) ≤ ENNReal.ofReal (d ^ n - c ^ n) *
        μ {x | a < dist p x ∧ dist p x ≤ b ∧
          ∃ z ∈ U, dist p x + dist x z = dist p z})
    : ∃ ν : Measure Y, IsLocallyFiniteMeasure ν ∧
      μ.map (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y) = volume.prod ν ∧
      (IsOpenPosMeasure μ → IsOpenPosMeasure ν) := by
  let : IsUnifLocDoublingMeasure μ := ⟨⟨(2 ^ n : ℝ).toNNReal, by
    filter_upwards [self_mem_nhdsWithin] with r hr x
    change 0 < r at hr
    have H := closedBall_power_comparison_of_directional_comparison μ n hn hcmp x r (2 * r)
      hr (by linarith)
    have he : 2 * r / r = 2 := by field_simp [hr.ne']
    simpa only [he, ENNReal.ofNNReal_toNNReal] using H⟩⟩
  apply l2Product_exists_locallyFinite_factor_of_translated_closedBall μ
  intro t x r hr
  have H := measure_closedBall_horizontal_eq_of_directional_comparison μ n hn hcmp
    x.snd (x.fst + t) x.fst hr
  simpa only [WithLp.fst, WithLp.snd, Prod.mk.eta, toLp_ofLp] using H


/-- The same factor has the uniform coefficient 42^n/21 required by anisotropic covers. -/
theorem transverse_closedBall_scale_comparison
    [MeasurableSpace (WithLp 2 (ℝ × Y))] [BorelSpace (WithLp 2 (ℝ × Y))]
    (μ : Measure (WithLp 2 (ℝ × Y))) [IsLocallyFiniteMeasure μ]
    (ν : Measure Y) [SFinite ν]
    (hprod : μ.map (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y) = volume.prod ν)
    (n : ℕ) (hn : 0 < n)
    (hcmp : ∀ (p : WithLp 2 (ℝ × Y)) (a b c d : ℝ) (U : Set (WithLp 2 (ℝ × Y))),
      0 ≤ a → a ≤ b → b ≤ c → c ≤ d → IsOpen U →
      (∀ z ∈ U, c < dist p z ∧ dist p z ≤ d) →
      μ U * ENNReal.ofReal (b ^ n - a ^ n) ≤ ENNReal.ofReal (d ^ n - c ^ n) *
        μ {x | a < dist p x ∧ dist p x ≤ b ∧
          ∃ z ∈ U, dist p x + dist x z = dist p z})
    (y : Y) {r : ℝ} (hr : 0 < r) :
    ν (closedBall y (7 * r / 2)) ≤
      (((42 : ℝ≥0) ^ n / 21 : ℝ≥0) : ℝ≥0∞) * ν (closedBall y (r / 6)) := by
  have H := transverse_closedBall_power_comparison μ ν hprod n hn hcmp y
    (r / 6) (7 * r / 2) (by positivity) (by linarith)
  have he₁ : 2 * (7 * r / 2) / (r / 6) = 42 := by field_simp; ring
  have he₂ : r / 6 / (7 * r / 2) = (1 : ℝ) / 21 := by field_simp; ring
  rw [he₁, he₂] at H
  norm_num [ENNReal.ofReal_mul, ENNReal.ofReal_pow, ENNReal.ofReal_div_of_pos,
    ENNReal.coe_div, ENNReal.coe_pow, div_eq_mul_inv] at H ⊢
  exact H

end MeasureTheory.Measure
