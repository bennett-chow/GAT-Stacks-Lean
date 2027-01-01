/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeMixedLaw

/-! # Uniform energy of a scalar partition against a mixed test -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The mixed trace of the local Hessians gives the compact Green
differences G. The two first jets g and h are evaluated in the
unit energy direction of the patched differential. Only pointwise
choices of that direction and the two overlap values are needed. -/
def nativePartitionGreen {X : Type*} [MeasurableSpace X] (σ : Measure X)
    (p : X → ℝ) (α M : ℝ) : Prop :=
  ∃ (n : ℕ) (G : Fin n → X → ℝ) (H : X → ℝ),
    (∀ i, Integrable (G i) σ ∧ (∫ z, G i z ∂σ) = 0) ∧
    Integrable H σ ∧ (∫ z, H z ∂σ) ≤ M ∧
    ∀ᵐ z ∂σ, ∃ (w U V g h P Q : Fin n → ℝ) (u v : ℝ),
      (∑ i, w i) = 1 ∧ (∑ i, h i) = 0 ∧ (∑ i, Q i) = 0 ∧
      p z = ((∑ i, w i * g i) + ∑ i, U i * h i) ^ 2 ∧
      (∑ i, |h i|) ^ 2 + (∑ i, |Q i|) ≤ H z ∧
      ∀ i, G i z = w i * P i - V i * Q i ∧ 0 ≤ w i ∧
        (0 < w i → g i ^ 2 ≤ P i) ∧ (h i ≠ 0 → |U i - u| ≤ Real.sqrt α) ∧
        (Q i ≠ 0 → |V i - v| ≤ α)

/-- No pointwise bound on the mixed form is needed. Only its
integrated trace, measured by the cost of the partition, enters. -/
def nativePartitionEnergyContract : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] (σ : Measure X) (p : X → ℝ) (α M : ℝ),
    Integrable p σ → 0 ≤ α → nativePartitionGreen σ p α M →
    (∫ z, p z ∂σ) ≤ 2 * α * M

private theorem centered_sum {n : ℕ} (U h : Fin n → ℝ) (u a : ℝ)
    (hh : (∑ i, h i) = 0) (hu : ∀ i, h i ≠ 0 → |U i - u| ≤ a) :
    |∑ i, U i * h i| ≤ a * ∑ i, |h i| := by
  have he : (∑ i, (U i - u) * h i) = ∑ i, U i * h i := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hh, mul_zero, sub_zero]
  rw [← he, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hi : h i = 0
  · simp [hi]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hu i hi) (abs_nonneg _)

private theorem averaged_jet {n : ℕ} (w g P : Fin n → ℝ) (hw : (∑ i, w i) = 1)
    (h : ∀ i, 0 ≤ w i ∧ (0 < w i → g i ^ 2 ≤ P i)) :
    (∑ i, w i * g i) ^ 2 ≤ ∑ i, w i * P i := by
  have hcs : (∑ i, w i * g i) ^ 2 ≤ (∑ i, w i) * ∑ i, w i * g i ^ 2 := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun i _ => (h i).1
    · exact fun i _ => mul_nonneg (h i).1 (sq_nonneg _)
    · exact fun i _ => le_of_eq (by ring)
  rw [hw, one_mul] at hcs
  refine hcs.trans (Finset.sum_le_sum fun i _ => ?_)
  rcases (h i).1.eq_or_lt with hi | hi
  · simp [← hi]
  exact mul_le_mul_of_nonneg_left ((h i).2 hi) hi.le

/-- Center only at the point of evaluation. Combine the two errors
before integrating, so no reference chart or unit direction has
to be selected measurably. -/
theorem native_partition_energy : nativePartitionEnergyContract := by
  intro X _ σ p α M hp hα hs
  obtain ⟨n, G, H, hG, hH, hM, hpt⟩ := hs
  have hi : Integrable (fun z => ∑ i, G i z) σ :=
    integrable_finsetSum _ fun i _ => (hG i).1
  have hi0 : (∫ z, ∑ i, G i z ∂σ) = 0 := by
    rw [integral_finsetSum _ (fun i _ => (hG i).1)]
    exact Finset.sum_eq_zero fun i _ => (hG i).2
  have hb : ∀ᵐ z ∂σ, p z ≤ 2 * (∑ i, G i z) + 2 * α * H z := by
    filter_upwards [hpt] with z hz
    obtain ⟨w, U, V, g, h, P, Q, u, v, hw, hh, hQ, he, ht, hdata⟩ := hz
    have ha := averaged_jet w g P hw (fun i => ⟨(hdata i).2.1, (hdata i).2.2.1⟩)
    have hu := centered_sum U h u (Real.sqrt α) hh (fun i => (hdata i).2.2.2.1)
    have hu2 := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hu)).mpr hu
    rw [sq_abs, mul_pow, Real.sq_sqrt hα] at hu2
    have hv := (le_abs_self _).trans (centered_sum V Q v α hQ (fun i => (hdata i).2.2.2.2))
    have heq : (∑ i, G i z) = (∑ i, w i * P i) - ∑ i, V i * Q i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => (hdata i).1
    rw [he, heq]
    linarith only [ha, hu2, hv, mul_le_mul_of_nonneg_left ht hα,
      sq_nonneg ((∑ i, w i * g i) - ∑ i, U i * h i)]
  have hle := integral_mono_ae hp ((hi.const_mul 2).add (hH.const_mul (2 * α))) hb
  simp only [Pi.add_apply, integral_add (hi.const_mul 2) (hH.const_mul (2 * α)),
    integral_const_mul, hi0, mul_zero, zero_add] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left hM (by positivity))

end DifferentialGeometry.PDE.RicciFlow
end
