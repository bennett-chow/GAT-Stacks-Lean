/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingRealHessianWeights
import RicciFlow.Bamler.Structure.StrongSplittingRealExponentialHessianWeights
import RicciFlow.Analysis.Heat.Evolving.WeightedProductEnergy

/-! # Combined real powers and exponential Hessian weights

Weighted Cauchy--Schwarz combines the two individual real-power estimates
on the original strong-coordinate band, retaining the homogeneous radius degree.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Calculus RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The two real-power weights may occur simultaneously, with uniform control
throughout the displayed exponent ranges and at every positive radius. -/
theorem IsStrongSplittingMap.combined_rpow_exp_hessian_energy_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) (n : ℕ) (p q : ℝ)
    (hp : p ∈ Icc (0 : ℝ) (n + 1)) (hq : q ∈ Icc (0 : ℝ) (n + 1))
    (hsmall : δ ≤ (min ε (16 * (n + 1 : ℝ))⁻¹) ^ 2 / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / 8)) (i j l : Fin k) :
    (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), ∫ x,
      normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (y i t) x) *
        Real.sqrt (normGradSqFun (S.base.metric t) (y j t) x) ^ p * |y l t x| ^ q *
        Real.exp (α * RicciFlow.Bamler.Entropy.kernelPotential S.base.metric K t T z x)
        ∂conjugateKernelMeasure S.base.metric K T z t) ≤
      r ^ q *
        (Real.sqrt (strongSplittingExponentialHessianBound (Module.finrank ℝ E) ε n) *
        Real.sqrt (2 * δ / ε + Real.sqrt (2 * δ / ε) *
          Real.sqrt ((128 * (n + 1 : ℝ) * (2 * n + 3) / ε) *
            (32 * (n + 1 : ℝ) / ε) ^ (2 * n + 1)))) := by
  let η := min ε (16 * (n + 1 : ℝ))⁻¹
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T z t
  let H := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x)
  let w := fun t x => Real.exp (α * RicciFlow.Bamler.Entropy.kernelPotential g K t T z x)
  let u := fun t x => Real.sqrt (normGradSqFun (g t) (y j t) x) ^ p * w t x
  let v := fun t x => |y l t x| ^ q
  let C := (128 * (n + 1 : ℝ) * (2 * n + 3) / ε) * (32 * (n + 1 : ℝ) / ε) ^ (2 * n + 1)
  let A := strongSplittingExponentialHessianBound (Module.finrank ℝ E) ε n
  let B := 2 * δ / ε + Real.sqrt (2 * δ / ε) * Real.sqrt C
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
  have hHi := hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc horder.1)
    hmetric (hS.smoothMetric.metricTensor_cont.mono (htime.trans hcarrier)) (y i)
    ((hy.smooth i).mono (prod_mono hsub Subset.rfl))
  have hgradc := ((contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric
    ((hy.smooth j).mono (prod_mono hsub Subset.rfl))).continuousOn.sqrt).rpow_const
      (fun _ _ => Or.inr hp.1)
  have hf := (RicciFlow.Bamler.Entropy.kernelPotential_contMDiffOn_earlier hK hTb z).mono
    (prod_mono (show Icc s d ⊆ Ico a T from
      fun t ht => ⟨ha.trans (hsub ht).1, ht.2.trans_lt horder.2⟩) Subset.rfl)
  have hw : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hf.continuousOn)
  have huc : ContinuousOn (Function.uncurry u) (Icc s d ×ˢ univ) := hgradc.mul hw
  have hvc := (((hy.smooth l).mono (prod_mono hsub Subset.rfl)).continuousOn.abs).rpow_const
    (fun _ _ => Or.inr hq.1)
  have hcs := (weighted_abs_product_time_integrable_and_le_sqrt_energies hK hg
    (ha.trans hstart) horder.1.le horder.2 hTb z H u v hHi huc hvc
    (fun _ _ _ => normSq0S_nonneg _ _ _ _)).2
  have hprod0 (t : ℝ) (x : M) : 0 ≤ u t x * v t x :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.exp_pos _).le)
      (Real.rpow_nonneg (abs_nonneg _) _)
  simp only [abs_of_nonneg (hprod0 _ _)] at hcs
  have hmin : η ≤ min ε (8 * (n + 2 : ℝ))⁻¹ :=
    min_le_min le_rfl (inv_anti₀ (by positivity) (by nlinarith only [Nat.cast_nonneg (α := ℝ) n]))
  have hsmallG : δ ≤ (min ε (8 * (n + 2 : ℝ))⁻¹) ^ 2 / 2 :=
    hsmall.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hη0.le hmin 2) (by norm_num))
  have hG := (hy.mixed_gradient_rpow_exp_hessian_energy_integrable_and_le hS hK hg ha hTb
    hflow hcarrier hδ hε hr n (2 * p)
    ⟨by linarith only [hp.1], by linarith only [hp.2]⟩ hsmallG
    (show 2 * α ∈ Icc (0 : ℝ) (1 / 4) from
      ⟨by linarith only [hα.1], by linarith only [hα.2]⟩) i j).2
  have hflowδ : Ioo (splittingStart T δ r) T ⊆ J.regular :=
    (Ioo_subset_Ioo ha le_rfl).trans hflow
  have hcarrierδ : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier := by
    intro t ht
    apply hcarrier
    refine ⟨ha.trans ht.1, ht.2.trans ?_⟩
    dsimp only [splittingEnd]
    exact sub_le_self _ (mul_nonneg hδ.le (sq_nonneg r))
  have hY := hy.coordinate_rpow_hessian_energy_le hS hK hg ha hTb hflowδ hcarrierδ
    hδ hε hr n (2 * q) ⟨by linarith only [hq.1], by linarith only [hq.2]⟩ hsmall i l
  have hpow (a b : ℝ) (ha : 0 ≤ a) : (a ^ b) ^ (2 : ℕ) = a ^ (2 * b) := by
    rw [mul_comm (2 : ℝ) b, Real.rpow_mul ha, Real.rpow_two]
  have hU : (∫ t in s..d, ∫ x, H t x * u t x ^ 2 ∂ν t) ≤ A := by
    have hexp (t : ℝ) (x : M) : w t x ^ 2 =
        Real.exp ((2 * α) * RicciFlow.Bamler.Entropy.kernelPotential g K t T z x) := by
      dsimp only [w]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    calc
      _ = ∫ t in s..d, ∫ x, H t x *
          Real.sqrt (normGradSqFun (g t) (y j t) x) ^ (2 * p) *
            Real.exp ((2 * α) * RicciFlow.Bamler.Entropy.kernelPotential g K t T z x) ∂ν t := by
        apply intervalIntegral.integral_congr
        intro t _
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp only [u]
        rw [mul_pow, hpow _ _ (Real.sqrt_nonneg _), hexp]
        ring
      _ ≤ A := hG
  have hV : (∫ t in s..d, ∫ x, H t x * v t x ^ 2 ∂ν t) ≤ r ^ (2 * q) * B := by
    simpa only [H, v, hpow _ _ (abs_nonneg _), B, C] using hY
  have hb := mul_le_mul (Real.sqrt_le_sqrt hU) (Real.sqrt_le_sqrt hV)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.sqrt_mul (Real.rpow_nonneg hr.le (2 * q)), ← hpow r q hr.le,
    Real.sqrt_sq (Real.rpow_nonneg hr.le q)] at hb
  calc
    _ = ∫ t in s..d, ∫ x, H t x * (u t x * v t x) ∂ν t := by
      apply intervalIntegral.integral_congr
      intro t _
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp only [H, u, v, w, g]
      ring
    _ ≤ Real.sqrt A * (r ^ q * Real.sqrt B) := hcs.trans hb
    _ = _ := by ring

end RicciFlow.Bamler.Structure
