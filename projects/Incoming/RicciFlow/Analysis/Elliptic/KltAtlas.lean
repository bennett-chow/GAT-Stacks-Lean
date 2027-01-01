/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.JacobianChart
import RicciFlow.Analysis.Elliptic.CrossingAtlas

/-! # The mixed moment on a finite resolution atlas -/

open Filter

namespace MeasureTheory

variable {d N : ℕ} {a b : Fin d → ℝ} {u v : (Fin d → ℂ) → ℝ}

/-- The local integral involves just one normal crossings exponent
per coordinate, even when both densities vanish. -/
theorem IsJacobianChart.integrable (chart : IsJacobianChart u v a b)
    {p : ℝ} (hp : 1 < p) (ha : ∀ i, -1 < p * a i + (1 - p) * b i)
    (mu : Measurable u) (mv : Measurable v) :
    Integrable (fun z => v z * (u z / v z) ^ p) (polydiskArea (Fin d)) := by
  obtain ⟨A, B, hA, hB, bounds⟩ := chart.bounds
  refine ((integrable_crossing_power ha).const_mul (A ^ p * B ^ (1 - p))).mono'
    (mv.mul ((mu.div mv).pow_const p)).aestronglyMeasurable ?_
  filter_upwards [bounds, ae_polydisk_area] with z h nz
  have pos := (mul_pos hB (Finset.prod_pos fun i _ =>
    Real.rpow_pos_of_pos (nz i).1 (2 * b i))).trans_le h.2.2
  rw [Real.norm_of_nonneg (mul_nonneg pos.le (Real.rpow_nonneg (div_pos h.1 pos).le _))]
  exact Real.jacobian_chart_bound hp (fun i => (nz i).1) h.1.le hA.le hB h.2.1 h.2.2

variable {X : Type*} [MeasurableSpace X] {V : Measure X} {f J : X → ℝ}
  {φ : Fin N → (Fin d → ℂ) → X} {α β : Fin N → Fin d → ℝ}

/-- A finite polydisk presentation of a smooth resolution volume
and two densities. Charts may be repeated to absorb a bounded
coordinate density. Values on the omitted divisors are immaterial. -/
structure HasKltCharts (V : Measure X) (f J : X → ℝ)
    (φ : Fin N → (Fin d → ℂ) → X) (α β : Fin N → Fin d → ℝ) : Prop where
  adapted : Measurable f
  ambient : Measurable J
  maps : ∀ k, Measurable (φ k)
  cover : V ≤ ∑ k, (polydiskArea (Fin d)).map (φ k)
  discrepancy : ∀ k i, -1 < α k i
  charts : ∀ k, IsJacobianChart (f ∘ φ k) (J ∘ φ k) (α k) (β k)

/-- The exceptional set has zero measure for the smooth volume. -/
theorem HasKltCharts.positive (atlas : HasKltCharts V f J φ α β) :
    ∀ᵐ x ∂V, 0 < f x ∧ 0 < J x := by
  apply Eventually.filter_mono (ae_mono atlas.cover)
  refine ae_finsetSum_measure_iff.mpr fun k _ => ?_
  refine (ae_map_iff (p := fun x => 0 < f x ∧ 0 < J x) (atlas.maps k).aemeasurable
    ((measurableSet_lt measurable_const atlas.adapted).inter
      (measurableSet_lt measurable_const atlas.ambient))).mpr ?_
  obtain ⟨_, B, _, hB, bounds⟩ := (atlas.charts k).bounds
  filter_upwards [bounds, ae_polydisk_area] with z h nz
  exact ⟨h.1, (mul_pos hB (Finset.prod_pos fun i _ =>
    Real.rpow_pos_of_pos (nz i).1 (2 * β k i))).trans_le h.2.2⟩

/-- Test any proposed exponent directly in the actual weighted volume. -/
theorem HasKltCharts.moment (atlas : HasKltCharts V f J φ α β)
    {p : ℝ} (hp : 1 < p) (ha : ∀ k i, -1 < p * α k i + (1 - p) * β k i) :
    Integrable (fun x => (f x / J x) ^ p) (V.withDensity fun x => ENNReal.ofReal (J x)) := by
  have meas := (atlas.adapted.div atlas.ambient).pow_const p
  have int : Integrable (fun x => J x * (f x / J x) ^ p) V := by
    apply Integrable.mono_measure _ atlas.cover
    refine integrable_finsetSum_measure.mpr fun k _ => ?_
    apply (integrable_map_measure (atlas.ambient.mul meas).aestronglyMeasurable
      (atlas.maps k).aemeasurable).mpr
    exact (atlas.charts k).integrable hp (ha k) (atlas.adapted.comp (atlas.maps k))
      (atlas.ambient.comp (atlas.maps k))
  rw [integrable_withDensity_iff_integrable_smul' atlas.ambient.ennreal_ofReal
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  apply int.congr
  filter_upwards [atlas.positive] with x hx
  rw [smul_eq_mul, ENNReal.toReal_ofReal hx.2.le]

end MeasureTheory
