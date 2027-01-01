/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscNormalize

/-! # The reference comparison under the projection differential -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- At the center, transfer the unprojected determinant bound
and the strict lower comparison to the projected frame. -/
def nativeDiscReferenceContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (a e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (G h : E →L[ℝ] E →L[ℝ] ℝ) (K : E →L[ℂ] E) (V : E → ℝ) (du c N A B : ℝ),
    0 < c → 0 ≤ A → ‖K‖ ≤ B → Function.Injective K →
    (∀ v w, h v w = h w v) → (∀ v, v ≠ 0 → 0 < h v v) →
    (∀ v, h v v ≤ A * ‖v‖ ^ 2) →
    Matrix.of (fun i j => G (K (e i)) (K (e j))) = 1 →
    (Matrix.of (fun i j => G (a i) (a j))).det ≤
      N * (Matrix.of (fun i j => h (a i) (a j))).det →
    (Module.finrank ℝ E : ℝ) ≤ du →
    (∀ v, V v + c * h (K v) (K v) ≤ G (K v) (K v)) →
    let H := nativeDiscForm h K
    let P := du - ∑ i, V (e i)
    0 ≤ P ∧ (∀ v, V v ≤ G (K v) (K v)) ∧
    (∀ v w, H v w = H w v) ∧ (∀ v, v ≠ 0 → 0 < H v v) ∧
    (∑ i, H (e i) (e i)) ≤ (1 / c) * P ∧
    1 ≤ N * (Matrix.of (fun i j => H (e i) (e j))).det ∧
    ∀ v, H v v ≤ A * B ^ 2 * ‖v‖ ^ 2

/-- Both determinants acquire the same nonnegative factor.
Summing the strict inequality in the normalized frame costs
one unit per real dimension. -/
theorem native_disc_reference : nativeDiscReferenceContract := by
  intro E _ _ _ a e G h K V du c N A B hc ha hk hi hs hp hb he hn hd hv H P
  have hpos (v : E) (h₀ : v ≠ 0) : 0 < H v v :=
    hp (K v) (fun h' => h₀ (hi (h'.trans (map_zero _).symm)))
  have hnn (v : E) : 0 ≤ H v v := by
    by_cases h₀ : v = 0
    · simp [h₀]
    · exact (hpos v h₀).le
  have hdiag (i) : V (e i) + c * H (e i) (e i) ≤ 1 := by
    have ht := congrArg (fun M => M i i) he
    simp only [Matrix.of_apply, Matrix.one_apply, ite_true] at ht
    exact (hv (e i)).trans ht.le
  have hsum : c * ∑ i, H (e i) (e i) ≤ P := by
    have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hdiag i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at ht
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at ht
    exact le_sub_iff_add_le'.mpr (ht.trans hd)
  refine ⟨(mul_nonneg hc.le (Finset.sum_nonneg fun i _ => hnn _)).trans hsum, ?_,
    fun v w => hs _ _, hpos, ?_, ?_, ?_⟩
  · intro v
    exact (le_add_of_nonneg_right (mul_nonneg hc.le (hnn v))).trans (hv v)
  · rw [one_div, le_inv_mul_iff₀ hc]
    exact hsum
  · have h₁ := (native_disc_jacobian_change a e K G).2
    have h₂ := (native_disc_jacobian_change a e K h).2
    rw [he, Matrix.det_one] at h₁
    change 1 ≤ N * (Matrix.of fun i j => h (K (e i)) (K (e j))).det
    rw [h₂, h₁, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by positivity))
      (by positivity)
  · intro v
    have hle := (K.le_opNorm v).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [mul_pow] at hsq
    rw [mul_assoc]
    exact (hb _).trans (mul_le_mul_of_nonneg_left hsq ha)

end DifferentialGeometry.PDE.RicciFlow
end
