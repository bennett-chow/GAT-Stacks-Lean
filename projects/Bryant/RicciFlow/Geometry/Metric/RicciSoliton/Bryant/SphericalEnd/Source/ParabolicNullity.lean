/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicBall
import Mathlib.MeasureTheory.Measure.Real

/-! # Null sets in past slices from four-dimensional parabolic covers

In the codimension-four case of Bamler III, Theorem 15.28(a),(b), take the
covering exponent with ε = 1. At radius `r` the number of parabolic balls is
at most a constant times `r⁻³`. Each time slice of a ball has mass at most
a constant times `r⁴` under the same later-pole measure. The product tends
to zero. The statement allows distinct covers at every radius and does not
require measurable bad sets. The geometric covering and the common-pole
mass estimate are explicit inputs.
-/

open Set Filter MeasureTheory Bamler
open scoped Topology NNReal ENNReal
noncomputable section
namespace BryantBlueprint

/-- Slice through the actual two-sided parabolic ball at time `s`. -/
def parabolicBallSlice {I : Set ℝ} (F : MetricFlow I) (s : I)
    (c : F.SpaceTime) (r : ℝ≥0) (hc : (c.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I) : Set (F.Slice s) :=
  {z | (⟨s,z⟩ : F.SpaceTime) ∈ F.parabolicBall c r hc}

/-- A cover of one exceptional slice with the codimension-four counting bound
and the four-dimensional common-pole mass estimate makes it kernel-null. -/
theorem kernel_null_of_parabolic_covers {I : Set ℝ} (F : MetricFlow I) {s t : I}
    (hst : s < t) (p : F.Slice t) (E : Set (F.Slice s))
    (r : ℕ → ℝ≥0) (hr : Tendsto (fun i => (r i : ℝ)) atTop (𝓝 0))
    (A B : ℝ) (hB : 0 ≤ B)
    (hc : ∀ᶠ i in atTop, ∃ (n : ℕ) (c : Fin n → F.SpaceTime)
      (ht : ∀ j, ((c j).time : ℝ) - (r i ^ 2 : ℝ≥0) ∈ I),
      E ⊆ ⋃ j, parabolicBallSlice F s (c j) (r i) (ht j) ∧
      (n : ℝ) * (r i : ℝ) ^ 3 ≤ A ∧
      ∀ j, (F.kernelProbability s t hst.le p).toMeasure.real
        (parabolicBallSlice F s (c j) (r i) (ht j)) ≤ B * (r i : ℝ) ^ 4) :
    (F.kernelProbability s t hst.le p).toMeasure E = 0 := by
  let μ := (F.kernelProbability s t hst.le p).toMeasure
  have hE : ∀ᶠ i in atTop, μ.real E ≤ A * B * (r i : ℝ) := by
    filter_upwards [hc] with i hi
    obtain ⟨n,c,ht,hcover,hcard,hmass⟩ := hi
    let U := fun j => parabolicBallSlice F s (c j) (r i) (ht j)
    calc
      μ.real E ≤ μ.real (⋃ j, U j) := measureReal_mono hcover
      _ ≤ ∑ j, μ.real (U j) := measureReal_iUnion_fintype_le U
      _ ≤ ∑ _ : Fin n, B * (r i : ℝ) ^ 4 := Finset.sum_le_sum fun j _ => hmass j
      _ = ((n : ℝ) * (r i : ℝ) ^ 3) * (B * (r i : ℝ)) := by simp; ring
      _ ≤ A * (B * (r i : ℝ)) := mul_le_mul_of_nonneg_right hcard
        (mul_nonneg hB (r i).coe_nonneg)
      _ = A * B * (r i : ℝ) := by ring
  have hz := ge_of_tendsto (tendsto_const_nhds.mul hr) hE
  rw [mul_zero] at hz
  exact (measureReal_eq_zero_iff (measure_ne_top μ E)).mp
    (le_antisymm hz measureReal_nonneg)

/-- Countably many localized nullity estimates suffice for (15.46) in the
conjugate kernel of a fixed later pole. -/
theorem ae_regular_of_local_kernel_nullity {I : Set ℝ} (F : MetricFlow I) {s t : I}
    (hst : s < t) (p : F.Slice t) {U : Set (F.Slice s)} (W : ℕ → Set (F.Slice s))
    (hW : Uᶜ ⊆ ⋃ k, W k) (hnull : ∀ k, (F.kernelProbability s t hst.le p).toMeasure
      (Uᶜ ∩ W k) = 0) :
    ∀ᵐ z ∂(F.kernelProbability s t hst.le p).toMeasure, z ∈ U := by
  apply ae_iff.mpr
  apply measure_mono_null (t := ⋃ k, Uᶜ ∩ W k) _ (measure_iUnion_null hnull)
  intro z hz
  obtain ⟨k,hk⟩ := mem_iUnion.mp (hW hz)
  exact mem_iUnion.mpr ⟨k,hz,hk⟩

end BryantBlueprint
