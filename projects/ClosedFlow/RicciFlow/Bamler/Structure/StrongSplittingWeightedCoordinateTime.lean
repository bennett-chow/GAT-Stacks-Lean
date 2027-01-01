/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingCoordinateExponentialHessianSum
import RicciFlow.Bamler.Structure.StrongSplittingCoordinateSquareTime

/-! # Weighted sum of ordinary coordinate-square time derivatives

Bamler III, arXiv:2009.03243v2, `eq_partialt_yi2`, with the exponential
weight retained. The doubled-weight coordinate Hessian estimate and actual
probability-time mass preserve all dimensions, Fin0 and homogeneous r² scaling.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual summed coordinate-square time derivatives are integrable and
small on both closed epsilon faces, with the original carrier and no entropy
or positive-dimension assumption. -/
theorem IsStrongSplittingMap.coordinate_square_time_derivative_sum_exp_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) T ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hsmall : δ ≤ (min ε (1 / 32)) ^ 2 / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / 16)) :
    let F := fun t => ∫ x, (∑ i : Fin k, |deriv (fun s => y i s x ^ 2) t|) *
      Real.exp (α * kernelPotential S.base.metric K t T p x)
        ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        2 * (k : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) / ε) *
          Real.sqrt (Real.sqrt (strongSplittingExponentialHessianBound (Module.finrank ℝ E) ε 1) *
            Real.sqrt (2 * δ / ε + Real.sqrt (2 * δ / ε) *
              Real.sqrt ((1280 / ε) * (64 / ε) ^ 3))) * r ^ 2 := by
  classical
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T p t
  let N : ℝ := Module.finrank ℝ E
  let H := fun (i : Fin k) t x => normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x)
  let L := fun (i : Fin k) t => laplacian (LeviCivita (g t)) (g t) (y i t)
  let V := fun t x => (∑ i : Fin k, H i t x) * (∑ i : Fin k, y i t x ^ 2)
  let w := fun t x => Real.exp (α * kernelPotential g K t T p x)
  let P := fun t => ∫ x, Real.sqrt (V t x) * w t x ∂ν t
  let G := fun t => ∫ x, (∑ i : Fin k, |2 * y i t x * L i t x|) * w t x ∂ν t
  let F := fun t => ∫ x, (∑ i : Fin k, |deriv (fun q => y i q x ^ 2) t|) * w t x ∂ν t
  let A := strongSplittingExponentialHessianBound (Module.finrank ℝ E) ε 1
  let B := 2 * δ / ε + Real.sqrt (2 * δ / ε) * Real.sqrt ((1280 / ε) * (64 / ε) ^ 3)
  let C := Real.sqrt A * Real.sqrt B
  have hN : 0 ≤ N := Nat.cast_nonneg _
  change IntegrableOn F (Icc s d) ∧ (∫ t in s..d, F t) ≤ _
  have hη0 : 0 < min ε (1 / 32) := lt_min hε.1 (by norm_num)
  have hη1 : min ε (1 / 32) < 1 := (min_le_left _ _).trans_lt hε.2
  have hηsq : (min ε (1 / 32)) ^ 2 ≤ min ε (1 / 32) := by
    nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
  have hδε : δ < ε := by
    have hm := min_le_left ε (1 / 32)
    linarith only [hsmall, hηsq, hm, hε.1]
  have hs : splittingStart T δ r < s :=
    sub_lt_sub_left (mul_lt_mul_of_pos_right
      ((inv_lt_inv₀ hε.1 hδ).mpr hδε) (sq_pos_of_pos hr)) T
  have hd : d < splittingEnd T δ r :=
    sub_lt_sub_left (mul_lt_mul_of_pos_right hδε (sq_pos_of_pos hr)) T
  have hsubo : Icc s d ⊆ Ioo (splittingStart T δ r) (splittingEnd T δ r) :=
    fun t ht => ⟨hs.trans_le ht.1, ht.2.trans_lt hd⟩
  have hsub := hsubo.trans Ioo_subset_Icc_self
  have ho := splitting_time_order (T := T) hε.1 hε.2 hr
  have hsd : s ≤ d := ho.1.le
  have has : a ≤ s := ha.trans hs.le
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨has.trans ht.1, ht.2.trans ho.2.le⟩
  have hcar : Icc s d ⊆ J.carrier :=
    (Icc_subset_Icc hs.le ho.2.le).trans hcarrier
  have hys (i : Fin k) := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hym (i : Fin k) (t : ℝ) (ht : t ∈ Icc s d) : ContMDiff I 𝓘(ℝ) ∞ (y i t) :=
    contMDiffOn_univ.mp ((hys i).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨ht, mem_univ x⟩))
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hLc (i : Fin k) : ContinuousOn (Function.uncurry (L i)) (Icc s d ×ˢ univ) :=
    (contMDiffOn_laplacian_of_joint_metric_within_normed g hmetric (hys i)).continuousOn
  have hHc (i : Fin k) : ContinuousOn (Function.uncurry (H i)) (Icc s d ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc ho.1)
      hmetric (hS.smoothMetric.metricTensor_cont.mono hcar) (y i) (hys i)
  have hH0 (i : Fin k) (t : ℝ) (x : M) : 0 ≤ H i t x := normSq0S_nonneg _ _ _ _
  have hV0 (t : ℝ) (x : M) : 0 ≤ V t x :=
    mul_nonneg (Finset.sum_nonneg (fun i _ => hH0 i t x))
      (Finset.sum_nonneg (fun i _ => sq_nonneg (y i t x)))
  have hVc : ContinuousOn (Function.uncurry V) (Icc s d ×ˢ univ) :=
    (continuousOn_finsetSum Finset.univ (fun i _ => hHc i)).mul
      (continuousOn_finsetSum Finset.univ (fun i _ => (hys i).continuousOn.pow 2))
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).continuousOn.mono
    (prod_mono (show Icc s d ⊆ Ico a T from
      fun t ht => ⟨has.trans ht.1, ht.2.trans_lt ho.2⟩) Subset.rfl)
  have hwc : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hf)
  have hw0 (t : ℝ) (x : M) : 0 ≤ w t x := (Real.exp_pos _).le
  have hpointc : ContinuousOn
      (fun z : ℝ × M => (∑ i : Fin k, |2 * y i z.1 z.2 * L i z.1 z.2|) * w z.1 z.2)
      (Icc s d ×ˢ univ) :=
    (continuousOn_finsetSum Finset.univ (fun i _ =>
      ((continuousOn_const.mul (hys i).continuousOn).mul (hLc i)).abs)).mul hwc
  have hGc : ContinuousOn G (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt ho.2))
      hTb p htime _ hpointc
  have hderiv (i : Fin k) (t : ℝ) (ht : t ∈ Icc s d) (x : M) :
      deriv (fun q => y i q x ^ 2) t = 2 * y i t x * L i t x := by
    have hh := (hy.heat i t (hsub ht) x).hasDerivAt
      (Icc_mem_nhds (hsubo ht).1 (hsubo ht).2)
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_def, sliceLaplacian, L, g]
      using (hh.pow 2).deriv
  have heq (t : ℝ) (ht : t ∈ Icc s d) : F t = G t := by
    apply integral_congr_ae
    filter_upwards [] with x
    simp_rw [hderiv _ t ht x]
  have hFi : IntegrableOn F (Icc s d) :=
    IntegrableOn.congr_fun hGc.integrableOn_Icc (fun t ht => (heq t ht).symm)
      measurableSet_Icc
  have hpoint (t : ℝ) (ht : t ∈ Icc s d) (x : M) :
      (∑ i : Fin k, |2 * y i t x * L i t x|) * w t x ≤
        (2 * Real.sqrt N) * (Real.sqrt (V t x) * w t x) := by
    have hL (i : Fin k) : |L i t x| ≤ Real.sqrt N * Real.sqrt (H i t x) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hN]
      exact Real.sqrt_le_sqrt (laplacian_sq_le_dim_mul_normSq_hessTensorAt (g t) (hym i t ht) x)
    have hsum : (∑ i : Fin k, |y i t x * L i t x|) ≤
        Real.sqrt N * (∑ i : Fin k, Real.sqrt (H i t x) * Real.sqrt (y i t x ^ 2)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, Real.sqrt_sq_eq_abs]
      have hh := mul_le_mul_of_nonneg_left (hL i) (abs_nonneg (y i t x))
      nlinarith only [hh]
    have hcs := Real.sum_sqrt_mul_sqrt_le Finset.univ (fun i => hH0 i t x)
      (fun i => sq_nonneg (y i t x))
    have hsum' : (∑ i : Fin k, |y i t x * L i t x|) ≤ Real.sqrt N * Real.sqrt (V t x) := by
      apply hsum.trans
      dsimp only [V]
      rw [Real.sqrt_mul (Finset.sum_nonneg (fun i _ => hH0 i t x))]
      exact mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg N)
    have hid (i : Fin k) : |2 * y i t x * L i t x| = 2 * |y i t x * L i t x| := by
      rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp_rw [hid]
    rw [← Finset.mul_sum]
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum' (by norm_num : (0 : ℝ) ≤ 2)) (hw0 t x)
    convert hh using 1
    ring
  have hp (t : ℝ) (ht : t ∈ Icc s d) : G t ≤ (2 * Real.sqrt N) * P t := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hi (u : ℝ → M → ℝ)
        (hu : ContinuousOn (Function.uncurry u) (Icc s d ×ˢ univ)) : Integrable (u t) (ν t) :=
      (continuousOn_univ.mp (hu.uncurry_left t ht)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hPi := hi (fun t x => Real.sqrt (V t x) * w t x) (hVc.sqrt.mul hwc)
    have hGi := hi (fun t x => (∑ i : Fin k, |2 * y i t x * L i t x|) * w t x) hpointc
    have hh := integral_mono hGi (hPi.const_mul (2 * Real.sqrt N)) (hpoint t ht)
    rw [integral_const_mul] at hh
    exact hh
  have hprod := abs_product_time_integrable_and_le_sqrt_energies hK hg has hsd ho.2 hTb p
    (fun t x => Real.sqrt (V t x) * w t x) (fun _ _ => 1) (hVc.sqrt.mul hwc) continuousOn_const
  simp only [mul_one, one_pow,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hw0 _ _))] at hprod
  have hu2 (t : ℝ) (x : M) : (Real.sqrt (V t x) * w t x) ^ 2 =
      V t x * Real.exp ((2 * α) * kernelPotential g K t T p x) := by
    rw [mul_pow, Real.sq_sqrt (hV0 t x)]
    congr 1
    dsimp only [w]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hu2] at hprod
  have hOne : (∫ t in s..d, ∫ _x : M, (1 : ℝ) ∂ν t) = d - s := by
    calc
      _ = ∫ _t in s..d, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have htt : t ∈ Icc s d := by simpa only [uIcc_of_le hsd] using ht
        let : IsProbabilityMeasure (ν t) :=
          hK.isProbabilityMeasure_conjugate (htime htt).1 (htime htt).2 hTb p
        simp
      _ = d - s := by simp
  rw [hOne] at hprod
  have henergy := hy.coordinate_sq_exp_hessian_sum_integrable_and_le hS hK hg ha hTb
    hflow hcarrier hδ hε hr hsmall
    (show 2 * α ∈ Icc (0 : ℝ) (1 / 8) from
      ⟨by linarith only [hα.1], by linarith only [hα.2]⟩)
  have hlen : d - s ≤ r ^ 2 / ε := by
    dsimp only [s, d, splittingStart, splittingEnd]
    rw [div_eq_mul_inv]
    nlinarith only [mul_nonneg hε.1.le (sq_nonneg r)]
  have hPb : (∫ t in s..d, P t) ≤
      Real.sqrt ((k : ℝ) ^ 2 * r ^ 2 * C) * Real.sqrt (r ^ 2 / ε) :=
    hprod.2.trans (mul_le_mul (Real.sqrt_le_sqrt henergy.2) (Real.sqrt_le_sqrt hlen)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hPi : IntervalIntegrable P volume s d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hsd).mpr hprod.1
  have hGi : IntervalIntegrable G volume s d := hGc.intervalIntegrable_of_Icc (μ := volume) hsd
  have hroot : Real.sqrt ((k : ℝ) ^ 2 * r ^ 2 * C) = (k : ℝ) * r * Real.sqrt C := by
    rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) (sq_nonneg r)),
      Real.sqrt_mul (sq_nonneg (k : ℝ)), Real.sqrt_sq (Nat.cast_nonneg k), Real.sqrt_sq hr.le]
  have hrε : Real.sqrt (r ^ 2 / ε) = r * Real.sqrt ε⁻¹ := by
    rw [div_eq_mul_inv, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  refine ⟨hFi, ?_⟩
  calc
    (∫ t in s..d, F t) = ∫ t in s..d, G t := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact heq t (by simpa only [uIcc_of_le hsd] using ht)
    _ ≤ ∫ t in s..d, (2 * Real.sqrt N) * P t :=
      intervalIntegral.integral_mono_on hsd hGi (hPi.const_mul _) hp
    _ = (2 * Real.sqrt N) * ∫ t in s..d, P t := intervalIntegral.integral_const_mul _ _
    _ ≤ (2 * Real.sqrt N) *
        (Real.sqrt ((k : ℝ) ^ 2 * r ^ 2 * C) * Real.sqrt (r ^ 2 / ε)) :=
      mul_le_mul_of_nonneg_left hPb (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    _ = _ := by
      rw [hroot, hrε]
      change _ = 2 * (k : ℝ) * Real.sqrt (N / ε) * Real.sqrt C * r ^ 2
      rw [div_eq_mul_inv, Real.sqrt_mul hN]
      ring

end RicciFlow.Bamler.Structure
