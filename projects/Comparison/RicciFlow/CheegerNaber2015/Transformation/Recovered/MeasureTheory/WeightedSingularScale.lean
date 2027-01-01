/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.MeasureTheory.VariationSingularScale
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic

/-! Normalized variation bounds from the actual weighted-mass singular scale. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace MeasureTheory
variable {X J : Type*} [MeasurableSpace X]

/-- Above the singular scale, a bound for the actual weight gives a finite
variation mass and the normalized estimate. Positivity and finiteness of the
original volume prevent a degenerate real-valued quotient. -/
theorem variation_real_div_le_of_weighted_singularScale_lt
    (B : ℝ → Set X) (V : J → Measure X) (μ : Measure X) (f : J → X → ℝ)
    {δ R r A : ℝ} (hδ : 0 ≤ δ) (hr : 0 < r) (hrR : r < R)
    (hscale : variationSingularScale B V
      (fun j => μ.withDensity (fun x => ENNReal.ofReal (f j x))) δ R < r)
    (hB : MeasurableSet (B r)) (hμ0 : μ (B r) ≠ 0) (hμfin : μ (B r) ≠ ∞)
    (hA : 0 ≤ A) (hf : ∀ j, ∀ᵐ x ∂μ.restrict (B r), f j x ≤ A) (j : J) :
    V j (B r) < ∞ ∧ (V j).real (B r) / μ.real (B r) ≤ δ * A / r ^ 2 := by
  have hw : (μ.withDensity (fun x => ENNReal.ofReal (f j x))) (B r) ≤
      ENNReal.ofReal A * μ (B r) := by
    rw [withDensity_apply _ hB, ← setLIntegral_const]
    exact lintegral_mono_ae ((hf j).mono fun _ hx => ENNReal.ofReal_le_ofReal hx)
  have hv := variation_bound_of_singularScale_lt B V
    (fun a => μ.withDensity (fun x => ENNReal.ofReal (f a x))) δ
    (hr.le.trans hrR.le) hscale hrR j
  have hb := hv.trans (mul_le_mul_right hw (ENNReal.ofReal δ))
  have hright : ENNReal.ofReal δ * (ENNReal.ofReal A * μ (B r)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμfin)
  have hmass : V j (B r) < ∞ := ENNReal.lt_top_of_mul_ne_top_right
    (ne_of_lt (hb.trans_lt hright.lt_top)) (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
  refine ⟨hmass, ?_⟩
  have hbR := ENNReal.toReal_mono hright hb
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r),
    ENNReal.toReal_ofReal hδ, ENNReal.toReal_ofReal hA] at hbR
  have hvol : 0 < μ.real (B r) := ENNReal.toReal_pos hμ0 hμfin
  have hc : (V j).real (B r) * r ^ 2 ≤ δ * A * μ.real (B r) := by
    simpa only [Measure.real, mul_assoc, mul_comm, mul_left_comm] using hbR
  exact (div_le_div_iff₀ hvol (sq_pos_of_pos hr)).mpr hc

/-- On varying original measure spaces, tolerances tending to zero imply
vanishing normalized variation on a fixed observation radius. Both the cap
and the singular-scale bound need hold only eventually. -/
theorem tendsto_variation_real_div_zero_of_weighted_singularScale
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (B : ∀ i, ℝ → Set (X i)) (V : ∀ i, J → Measure (X i))
    (μ : ∀ i, Measure (X i)) (f : ∀ i, J → X i → ℝ)
    (δ R : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i) (hδzero : Tendsto δ atTop (𝓝 0))
    {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (hgeom : ∀ᶠ i in atTop, r < R i ∧
      variationSingularScale (B i) (V i)
        (fun j => (μ i).withDensity (fun x => ENNReal.ofReal (f i j x))) (δ i) (R i) < r ∧
      MeasurableSet (B i r) ∧ μ i (B i r) ≠ 0 ∧ μ i (B i r) ≠ ∞ ∧
      ∀ j, ∀ᵐ x ∂(μ i).restrict (B i r), f i j x ≤ A) (j : J) :
    (∀ᶠ i in atTop, V i j (B i r) < ∞) ∧
      Tendsto (fun i => (V i j).real (B i r) / (μ i).real (B i r)) atTop (𝓝 0) := by
  have hb : ∀ᶠ i in atTop, V i j (B i r) < ∞ ∧
      (V i j).real (B i r) / (μ i).real (B i r) ≤ δ i * A / r ^ 2 := by
    filter_upwards [hgeom] with i hi
    exact variation_real_div_le_of_weighted_singularScale_lt
      (B i) (V i) (μ i) (f i) (hδ i) hr hi.1 hi.2.1 hi.2.2.1
      hi.2.2.2.1 hi.2.2.2.2.1 hA hi.2.2.2.2.2 j
  refine ⟨hb.mono fun _ hi => hi.1, ?_⟩
  have ht : Tendsto (fun i => δ i * A / r ^ 2) atTop (𝓝 0) := by
    simpa only [zero_mul, zero_div] using (hδzero.mul_const A).div_const (r ^ 2)
  exact squeeze_zero' (Eventually.of_forall fun _ => div_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hb.mono fun _ hi => hi.2) ht
end MeasureTheory
