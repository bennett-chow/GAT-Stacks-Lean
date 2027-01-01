/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingCoordinateHessianSmall
import RicciFlow.Bamler.Structure.StrongSplittingMixedHessianSmall
import RicciFlow.Analysis.Heat.Evolving.PowerComparison

/-! # Real-power Hessian weights of strong coordinates

Larger even powers dominate every nonnegative real exponent in a bounded range,
including zeros of coordinates or gradients. The original-band estimates retain
all radii and their homogeneous coordinate degree.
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

/-- Real coordinate powers up to the chosen even degree have an explicit
Hessian energy bound tending to zero with the splitting error. -/
theorem IsStrongSplittingMap.coordinate_rpow_hessian_energy_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) (n : ℕ) (q : ℝ)
    (hq : q ∈ Icc (0 : ℝ) (2 * n + 2))
    (hsmall : δ ≤ (min ε (16 * (n + 1 : ℝ))⁻¹) ^ 2 / 2) (i j : Fin k) :
    (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), ∫ x,
      normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (y i t) x) *
        |y j t x| ^ q ∂conjugateKernelMeasure S.base.metric K T z t) ≤
      r ^ q * (2 * δ / ε + Real.sqrt (2 * δ / ε) *
        Real.sqrt ((128 * (n + 1 : ℝ) * (2 * n + 3) / ε) *
          (32 * (n + 1 : ℝ) / ε) ^ (2 * n + 1))) := by
  let η := min ε (16 * (n + 1 : ℝ))⁻¹
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T z t
  let H := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x)
  let w := fun t x => |y j t x|
  let C := (128 * (n + 1 : ℝ) * (2 * n + 3) / ε) * (32 * (n + 1 : ℝ) / ε) ^ (2 * n + 1)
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
    hmetric (hS.smoothMetric.metricTensor_cont.mono (hsub.trans hcarrier)) (y i)
    ((hy.smooth i).mono (prod_mono hsub Subset.rfl))
  have hw := ((hy.smooth j).mono (prod_mono hsub Subset.rfl)).continuousOn.abs
  have hw0 (t : ℝ) (x : M) : 0 ≤ w t x := abs_nonneg _
  have hqm : q ≤ ((2 * n + 2 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hq.2
  have hH0 (t : ℝ) (x : M) : 0 ≤ H t x := normSq0S_nonneg _ _ _ _
  have hbase := (rpow_energy_time_integrable_and_le hK hg (ha.trans hstart)
    horder.1.le horder.2 hTb z H w hHi hw (fun t _ x => hH0 t x)
    (fun t _ x => hw0 t x) hr hq.1 hqm).2
  have h0 := hy.hessian_energy_le_on_epsilon_band hS hK hg ha hTb
    (fun t ht => hflow ⟨ht.1, ht.2.trans (splitting_time_order hδ (hδε.trans_lt hε.2) hr).2⟩)
    hcarrier hδ hε hδε2 hr i
  have hh := hy.coordinate_hessian_energy_le_sqrt_delta hS hK hg ha hTb hflow hcarrier
    hδ hε hr n hsmall i j
  have hpow (v : ℝ) : |v| ^ (2 * n + 2) = v ^ (2 * n + 2) := by
    rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul, pow_mul, sq_abs]
  have hhigh : (∫ t in s..d, ∫ x, H t x * w t x ^ (2 * n + 2) ∂ν t) ≤
      Real.sqrt (2 * δ / ε) * Real.sqrt C * r ^ (2 * n + 2) := by
    simpa only [H, w, hpow, C] using hh
  have hdiv : (∫ t in s..d, ∫ x, H t x * w t x ^ (2 * n + 2) ∂ν t) / r ^ (2 * n + 2) ≤
      Real.sqrt (2 * δ / ε) * Real.sqrt C := by
    have hb := div_le_div_of_nonneg_right hhigh (pow_nonneg hr.le (2 * n + 2))
    simpa only [mul_div_cancel_right₀ _ (pow_ne_zero _ hr.ne')] using hb
  exact hbase.trans (mul_le_mul_of_nonneg_left (add_le_add h0 hdiv) (Real.rpow_nonneg hr.le q))


/-- Real gradient-length powers up to the chosen even degree have an explicit
Hessian energy bound tending to zero with the splitting error. -/
theorem IsStrongSplittingMap.mixed_gradient_rpow_hessian_energy_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) (n : ℕ) (q : ℝ)
    (hq : q ∈ Icc (0 : ℝ) (2 * n + 2))
    (hsmall : δ ≤ (min ε (8 * (n + 1 : ℝ))⁻¹) ^ 2 / 2) (i j : Fin k) :
    (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), ∫ x,
      normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (y i t) x) *
        Real.sqrt (normGradSqFun (S.base.metric t) (y j t) x) ^ q
        ∂conjugateKernelMeasure S.base.metric K T z t) ≤
      2 * δ / ε + Real.sqrt (2 * δ / ε) *
        Real.sqrt (((2 : ℝ) ^ (2 * n + 3) + (2 * n + 2 : ℝ) * 4 +
          (2 : ℝ) ^ (4 * n + 4)) / 2) := by
  let η := min ε (8 * (n + 1 : ℝ))⁻¹
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T z t
  let H := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x)
  let w := fun t x => Real.sqrt (normGradSqFun (g t) (y j t) x)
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
    hmetric (hS.smoothMetric.metricTensor_cont.mono (hsub.trans hcarrier)) (y i)
    ((hy.smooth i).mono (prod_mono hsub Subset.rfl))
  have hw := (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric
    ((hy.smooth j).mono (prod_mono hsub Subset.rfl))).continuousOn.sqrt
  have hw0 (t : ℝ) (x : M) : 0 ≤ w t x := Real.sqrt_nonneg _
  have hqm : q ≤ ((2 * n + 2 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hq.2
  have hH0 (t : ℝ) (x : M) : 0 ≤ H t x := normSq0S_nonneg _ _ _ _
  have hbase := (rpow_energy_time_integrable_and_le hK hg (ha.trans hstart)
    horder.1.le horder.2 hTb z H w hHi hw (fun t _ x => hH0 t x)
    (fun t _ x => hw0 t x) (r := 1) (by norm_num) hq.1 hqm).2
  have h0 := hy.hessian_energy_le_on_epsilon_band hS hK hg ha hTb
    (fun t ht => hflow ⟨ht.1, ht.2.trans (splitting_time_order hδ (hδε.trans_lt hε.2) hr).2⟩)
    hcarrier hδ hε hδε2 hr i
  have hh := hy.mixed_gradient_hessian_energy_le_sqrt_delta hS hK hg ha hTb hflow hcarrier
    hδ hε hr n hsmall i j
  have hpow (t : ℝ) (x : M) : w t x ^ (2 * n + 2) =
      normGradSqFun (g t) (y j t) x ^ (n + 1) := by
    dsimp only [w]
    rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul,
      Real.sq_sqrt (normGradSqFun_nonneg _ _ _)]
  have hhigh : (∫ t in s..d, ∫ x, H t x * w t x ^ (2 * n + 2) ∂ν t) ≤
      Real.sqrt (2 * δ / ε) * Real.sqrt (((2 : ℝ) ^ (2 * n + 3) +
        (2 * n + 2 : ℝ) * 4 + (2 : ℝ) ^ (4 * n + 4)) / 2) := by
    simpa only [hpow, H] using hh
  simp only [Real.one_rpow, one_pow, div_one, one_mul] at hbase
  exact hbase.trans (add_le_add h0 hhigh)

end RicciFlow.Bamler.Structure
