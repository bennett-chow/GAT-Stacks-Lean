/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeAnchorMean

/-! # One weighted patch on the original carrier -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Only agree on positive weight. The chart map need not
be invertible or preserve the chosen background volume. -/
def nativeWeightedPatchContract : Prop :=
  ∀ {G E : Type*} [MeasurableSpace G] [MeasurableSpace E]
    (ν : Measure G) (ρ : Measure E) (χ : G → E) (w d : G → ℝ) (u P : E → ℝ)
    (H : ℝ), 0 ≤ H → Measurable χ → Measurable w → (∀ x, 0 ≤ w x) →
    (∀ᵐ x ∂ν, w x ≠ 0 → d x = u (χ x)) →
    (ν.withDensity (fun x => ENNReal.ofReal (w x))).map χ ≤ ENNReal.ofReal H • ρ →
    Integrable (fun z => (u z - P z) ^ 2) ρ →
    Integrable (fun x => w x * (d x - P (χ x)) ^ 2) ν ∧
    (∫ x, w x * (d x - P (χ x)) ^ 2 ∂ν) ≤ H * ∫ z, (u z - P z) ^ 2 ∂ρ

/-- One chart contribution before summing the finite partition.
The log estimates are needed only on positive weight. -/
def nativePatchEstimates {G Y : Type*} [MeasurableSpace G] [MetricSpace Y]
    [MeasurableSpace Y] (j : G → Y) (ν : Measure G) (d : G → ℝ) (F : Set Y)
    (w : Y → ℝ) (U : ℝ → Y → ℝ) : Prop :=
  ∃ (D : ℝ) (e : ℝ → ℝ), 0 < D ∧ Tendsto e (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ e r ∧ Measurable (fun x => w x * U r x) ∧
      Integrable (fun x => w (j x) * (d x - U r (j x)) ^ 2) ν ∧
      (∫ x, w (j x) * (d x - U r (j x)) ^ 2 ∂ν) ≤ D * r ^ 2 ∧
      ∀ x, ∀ p ∈ F, dist x p ≤ r →
        |w x * U r x - w p * U r p| ≤ D / r * dist x p ∧
        (w x ≠ 0 → ∃ (V da db ddb : ℝ → ℝ) (B : ℝ),
          V (Real.log (Real.sqrt r)) - V (Real.log r) ≤ e r ∧
          ∀ t ≤ Real.log (Real.sqrt r), HasDerivAt (fun v => U (Real.exp v) x) (da t) t ∧
            HasDerivAt V (db t) t ∧ HasDerivAt db (ddb t) t ∧
            V t ≤ B ∧ 2 * da t ^ 2 ≤ ddb t)

/-- Integrate first with the weighted volume, then transport
the integral by the chart. Zero weight removes every condition
on the observable outside the active set. -/
theorem native_weighted_patch : nativeWeightedPatchContract := by
  intro G E _ _ ν ρ χ w d u P H hH hc hw hn he hd hi
  let f := fun z => (u z - P z) ^ 2
  let m := fun x => ENNReal.ofReal (w x)
  let μ := ν.withDensity m
  have hf : Integrable f (μ.map χ) := hi.of_measure_le_smul ENNReal.ofReal_ne_top hd
  have ht : ∀ᵐ x ∂ν, m x < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have ha : (fun x => (m x).toReal • f (χ x)) =ᵐ[ν] fun x => w x * (d x - P (χ x)) ^ 2 := by
    filter_upwards [he] with x hx
    unfold m f
    rw [ENNReal.toReal_ofReal (hn x), smul_eq_mul]
    by_cases hz : w x = 0
    · simp [hz]
    rw [hx hz]
  have hj : Integrable (fun x => f (χ x)) μ :=
    (integrable_map_measure hf.aestronglyMeasurable hc.aemeasurable).mp hf
  constructor
  · exact ((integrable_withDensity_iff_integrable_smul₀'
      hw.ennreal_ofReal.aemeasurable ht).mp hj).congr ha
  · rw [← integral_congr_ae ha, ← integral_withDensity_eq_integral_toReal_smul
      hw.ennreal_ofReal ht, ← integral_map hc.aemeasurable hf.aestronglyMeasurable]
    have hb := integral_mono_measure hd
      (ae_of_all _ fun x => sq_nonneg (u x - P x)) (hi.smul_measure ENNReal.ofReal_ne_top)
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hH] at hb
    exact hb

end DifferentialGeometry.PDE.RicciFlow
end
