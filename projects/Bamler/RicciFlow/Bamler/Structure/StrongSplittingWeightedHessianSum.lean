/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingCombinedHessianWeights
import RicciFlow.Analysis.Heat.Evolving.FiniteSumAbsoluteIntegral

/-! # Summed real-power Hessian weights

The combined weight bound is summed over all three coordinate indices,
with all spatial and time integrability derived on the original band.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Calculus RicciFlow.Geometry.Operator
open scoped Manifold ContDiff BigOperators

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The full three-coordinate sum has a uniform real-power bound with the
expected cubic coordinate count and homogeneous radius factor. -/
theorem IsStrongSplittingMap.combined_rpow_hessian_sum_energy_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) (n : ℕ) (p q : ℝ)
    (hp : p ∈ Icc (0 : ℝ) (n + 1)) (hq : q ∈ Icc (0 : ℝ) (n + 1))
    (hsmall : δ ≤ (min ε (16 * (n + 1 : ℝ))⁻¹) ^ 2 / 2) :
    (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), ∫ x,
      (∑ i : Fin k, normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (y i t) x)) *
        (∑ j : Fin k, Real.sqrt (normGradSqFun (S.base.metric t) (y j t) x) ^ p) *
        (∑ l : Fin k, |y l t x| ^ q)
        ∂conjugateKernelMeasure S.base.metric K T z t) ≤
      (k : ℝ) ^ 3 * r ^ q *
        (Real.sqrt (2 * δ / ε + Real.sqrt (2 * δ / ε) *
          Real.sqrt (((2 : ℝ) ^ (2 * n + 3) + (2 * n + 2 : ℝ) * 4 +
            (2 : ℝ) ^ (4 * n + 4)) / 2)) *
        Real.sqrt (2 * δ / ε + Real.sqrt (2 * δ / ε) *
          Real.sqrt ((128 * (n + 1 : ℝ) * (2 * n + 3) / ε) *
            (32 * (n + 1 : ℝ) / ε) ^ (2 * n + 1)))) := by
  classical
  let η := min ε (16 * (n + 1 : ℝ))⁻¹
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T z t
  let H := fun (i : Fin k) t x => normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x)
  let u := fun (j : Fin k) t x => Real.sqrt (normGradSqFun (g t) (y j t) x) ^ p
  let v := fun (l : Fin k) t x => |y l t x| ^ q
  let C := (128 * (n + 1 : ℝ) * (2 * n + 3) / ε) * (32 * (n + 1 : ℝ) / ε) ^ (2 * n + 1)
  let D := ((2 : ℝ) ^ (2 * n + 3) + (2 * n + 2 : ℝ) * 4 + (2 : ℝ) ^ (4 * n + 4)) / 2
  let A := 2 * δ / ε + Real.sqrt (2 * δ / ε) * Real.sqrt D
  let B := 2 * δ / ε + Real.sqrt (2 * δ / ε) * Real.sqrt C
  change (∫ t in s..d, ∫ x, (∑ i, H i t x) * (∑ j, u j t x) * (∑ l, v l t x) ∂ν t) ≤
    (k : ℝ) ^ 3 * r ^ q * (Real.sqrt A * Real.sqrt B)
  have hε0 := hε.1
  have hη0 : 0 < η := lt_min hε.1 (by positivity)
  have hηε : η ≤ ε := min_le_left _ _
  have hη1 : η < 1 := hηε.trans_lt hε.2
  have hηsq : η ^ 2 ≤ η := by nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
  have hδε2 : δ ≤ ε / 2 := by linarith only [hsmall, hηsq, hηε]
  have hδε : δ ≤ ε := by linarith only [hδε2, hε0]
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have horder := splitting_time_order (T := T) hε.1 hε.2 hr
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans horder.2.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hHc (i : Fin k) : ContinuousOn (Function.uncurry (H i)) (Icc s d ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc horder.1)
      hmetric (hS.smoothMetric.metricTensor_cont.mono (hsub.trans hcarrier)) (y i)
      ((hy.smooth i).mono (prod_mono hsub Subset.rfl))
  have huc (j : Fin k) : ContinuousOn (Function.uncurry (u j)) (Icc s d ×ˢ univ) :=
    ((contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric
      ((hy.smooth j).mono (prod_mono hsub Subset.rfl))).continuousOn.sqrt).rpow_const
        (fun _ _ => Or.inr hp.1)
  have hvc (l : Fin k) : ContinuousOn (Function.uncurry (v l)) (Icc s d ×ˢ univ) :=
    (((hy.smooth l).mono (prod_mono hsub Subset.rfl)).continuousOn.abs).rpow_const
      (fun _ _ => Or.inr hq.1)
  let G := fun (a : Fin k × Fin k × Fin k) t x => H a.1 t x * u a.2.1 t x * v a.2.2 t x
  have hGc (a : Fin k × Fin k × Fin k) :
      ContinuousOn (Function.uncurry (G a)) (Icc s d ×ˢ univ) :=
    ((hHc a.1).mul (huc a.2.1)).mul (hvc a.2.2)
  have hG0 (a : Fin k × Fin k × Fin k) (t : ℝ) (x : M) : 0 ≤ G a t x :=
    mul_nonneg (mul_nonneg (normSq0S_nonneg _ _ _ _)
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _)
  have heq (t : ℝ) (x : M) : (∑ a : Fin k × Fin k × Fin k, G a t x) =
      (∑ i, H i t x) * (∑ j, u j t x) * (∑ l, v l t x) := by
    simp only [G, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    calc
      _ = ∑ i, ∑ l, ∑ j, H i t x * u j t x * v l t x :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ l, ∑ i, ∑ j, H i t x * u j t x * v l t x := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun l _ => Finset.sum_comm)
  have hsum := moving_absolute_integral_sum_mul_le hK hg (ha.trans hstart)
    horder.1.le horder.2 hTb z G hGc (fun _ => 1)
  simp only [abs_one, one_mul, abs_of_nonneg (hG0 _ _ _)] at hsum
  calc
    _ = ∫ t in s..d, ∫ x, |∑ a : Fin k × Fin k × Fin k, G a t x| ∂ν t := by
      apply intervalIntegral.integral_congr
      intro t _
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← heq]
      exact (abs_of_nonneg (Finset.sum_nonneg (fun a _ => hG0 a t x))).symm
    _ ≤ ∑ a : Fin k × Fin k × Fin k, ∫ t in s..d, ∫ x, G a t x ∂ν t := hsum
    _ ≤ ∑ _a : Fin k × Fin k × Fin k, r ^ q * (Real.sqrt A * Real.sqrt B) := by
      apply Finset.sum_le_sum
      intro a _
      exact hy.combined_rpow_hessian_energy_le hS hK hg ha hTb hflow hcarrier
        hδ hε hr n p q hp hq hsmall a.1 a.2.1 a.2.2
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      ring

end RicciFlow.Bamler.Structure
