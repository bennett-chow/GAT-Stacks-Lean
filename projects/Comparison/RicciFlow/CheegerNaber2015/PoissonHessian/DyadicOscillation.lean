/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.OscillationMoments
import Mathlib.Algebra.Order.Field.GeomSum

/-! # Bounded oscillation from nested harmonic approximations -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace DifferentialGeometry.PoissonHessian

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}

/-- Replacing an auxiliary constant by the actual mean costs at most a factor of two. -/
theorem setAverage_oscillation_le_twice_of_constant {u : X → ℝ} (hu : IntegrableOn u S μ)
    (h0 : μ S ≠ 0) (ht : μ S ≠ ⊤) (c : ℝ) :
    (⨍ x in S, ‖u x - ⨍ y in S, u y ∂μ‖ ∂μ) ≤ 2 * (⨍ x in S, ‖u x - c‖ ∂μ) := by
  let m := ⨍ y in S, u y ∂μ
  let v (x : X) := u x - c
  have hv : IntegrableOn v S μ := hu.sub (integrableOn_const ht)
  have hm : (⨍ x in S, v x ∂μ) = m - c := by
    rw [show v = _ from rfl,setAverage_fun_sub hu (integrableOn_const ht),setAverage_const h0 ht]
  have habs : ‖m - c‖ ≤ ⨍ x in S, ‖v x‖ ∂μ := by
    rw [← hm]
    exact norm_integral_le_integral_norm _
  have hmon := integral_mono_ae
    ((hu.sub (integrableOn_const (C := m) ht)).norm.smul_measure
      (by simpa only [Measure.restrict_apply_univ] using ENNReal.inv_ne_top.mpr h0))
    ((hv.norm.add (integrableOn_const (C := ‖c-m‖) ht)).smul_measure
      (by simpa only [Measure.restrict_apply_univ] using ENNReal.inv_ne_top.mpr h0))
    (Filter.Eventually.of_forall (fun x => norm_sub_le_norm_sub_add_norm_sub (u x) c m))
  rw [← Measure.restrict_apply_univ (μ := μ) (s := S)] at hmon
  simp only [Pi.sub_apply,Pi.add_apply] at hmon
  change (⨍ x in S, ‖u x-m‖ ∂μ) ≤ ⨍ x in S, ‖v x‖ + ‖c-m‖ ∂μ at hmon
  rw [setAverage_fun_add hv.norm (integrableOn_const ht),setAverage_const h0 ht,norm_sub_rev c m]
    at hmon
  linarith only [hmon,habs]

/-- Sum of the oscillations of increasingly fine corrections at a fixed terminal scale.
An increment at scale i contributes a geometric power of the ratio to scale j. -/
theorem oscillation_telescope_le {Y : Type*} (b : ℕ → Y → ℝ) {x z : Y} (j : ℕ)
    {D K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hb : |b 0 x - b 0 z| ≤ D)
    (hi : ∀ i < j, |(b (i + 1) x - b i x) - (b (i + 1) z - b i z)| ≤ K * θ ^ (j - 1 - i)) :
    |b j x - b j z| ≤ D + K / (1 - θ) := by
  let v (i : ℕ) := b i x - b i z
  have he : v j = v 0 + ∑ i ∈ Finset.range j, (v (i + 1) - v i) := by
    rw [Finset.sum_range_sub]
    ring
  have hs : (∑ i ∈ Finset.range j, |v (i + 1) - v i|) ≤
      ∑ i ∈ Finset.range j, K * θ ^ (j - 1 - i) := by
    apply Finset.sum_le_sum
    intro i hi'
    convert hi i (Finset.mem_range.mp hi') using 2
    dsimp [v]
    ring
  have hgeom : (∑ i ∈ Finset.range j, θ ^ (j - 1 - i)) ≤ (1 - θ)⁻¹ := by
    rw [Finset.sum_range_reflect (fun i => θ ^ i)]
    exact ((summable_geometric_of_lt_one hθ hθ1).sum_le_tsum _
      (fun i _ => pow_nonneg hθ i)).trans_eq (tsum_geometric_of_lt_one hθ hθ1)
  change |v j| ≤ _
  rw [he]
  apply (abs_add_le _ _).trans (add_le_add hb ((Finset.abs_sum_le_sum_abs _ _).trans (hs.trans ?_)))
  rw [← Finset.mul_sum,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hgeom hK

/-- Mean error of the terminal correction plus summable oscillations of the coarser corrections
give the uniform BMO seminorm on the test region. -/
theorem setAverage_oscillation_of_approximation {u : X → ℝ} (hu : IntegrableOn u S μ)
    (hS : MeasurableSet S) (h0 : μ S ≠ 0) (ht : μ S ≠ ⊤)
    (b : X → ℝ) (hb : IntegrableOn b S μ) (c : ℝ) {A D : ℝ}
    (he : (⨍ x in S, ‖u x - b x‖ ∂μ) ≤ A) (hD : ∀ x ∈ S, ‖b x - c‖ ≤ D) :
    (⨍ x in S, ‖u x - ⨍ y in S, u y ∂μ‖ ∂μ) ≤ 2 * (A + D) := by
  apply (setAverage_oscillation_le_twice_of_constant hu h0 ht c).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h := setIntegral_mono_on ((hu.sub (integrableOn_const (C := c) ht)).norm)
    ((hu.sub hb).norm.add (integrableOn_const (C := D) ht)) hS (fun x hx =>
      (norm_sub_le_norm_sub_add_norm_sub (u x) (b x) c).trans
        (add_le_add_right (hD x hx) _))
  have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (measureReal_nonneg : 0 ≤ μ.real S))
  simp only [← smul_eq_mul,← setAverage_eq] at h'
  simp only [Pi.add_apply,Pi.sub_apply] at h'
  rw [setAverage_fun_add (hu.fun_sub hb).norm (integrableOn_const ht),setAverage_const h0 ht] at h'
  exact h'.trans (add_le_add he le_rfl)

end DifferentialGeometry.PoissonHessian
