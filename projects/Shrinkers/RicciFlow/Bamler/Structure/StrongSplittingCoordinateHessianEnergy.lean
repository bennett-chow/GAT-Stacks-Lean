/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingGradientMoments
import RicciFlow.Bamler.Structure.StrongSplittingCoordinateLp
import RicciFlow.Geometry.Flow.RicciFlow.ConjugateHeatGradientCoordinatePower
import RicciFlow.MeasureTheory.Integral.SqrtProducts

/-! # Uniform coordinate-weighted Hessian energy

Actual coordinate and gradient moments bound the source and endpoint in
Bamler III `eq_nab2_no_nab`, for natural even coordinate weights. The
radius degree is retained explicitly; the original source is unchanged.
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

private theorem triple_integral_le
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f g h : X → ℝ} {B : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (hB : 0 ≤ B) (hF : (∫ x, f x ^ 4 ∂μ) ≤ 16)
    (hG : (∫ x, g x ^ 4 ∂μ) ≤ 16) (hH : (∫ x, h x ^ 2 ∂μ) ≤ B ^ 2) :
    (∫ x, f x * g x * h x ∂μ) ≤ 4 * B := by
  have hi {w : X → ℝ} (hw : Continuous w) : Integrable w μ :=
    hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfg := integral_sqrt_mul_sqrt_le (hi ((hf.pow 2).pow 2)) (hi ((hg.pow 2).pow 2))
    (fun x => sq_nonneg _) (fun x => sq_nonneg _)
  simp only [Pi.pow_apply] at hfg
  simp only [Real.sqrt_sq_eq_abs, abs_of_nonneg (sq_nonneg (f _)),
    abs_of_nonneg (sq_nonneg (g _))] at hfg
  simp only [← pow_mul, show (2 : ℕ) * 2 = 4 by norm_num] at hfg
  have hfg16 : (∫ x, (f x * g x) ^ 2 ∂μ) ≤ 16 := by
    simp_rw [mul_pow]
    apply hfg.trans
    have hh := mul_le_mul (Real.sqrt_le_sqrt hF) (Real.sqrt_le_sqrt hG)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    norm_num at hh
    exact hh
  have hpair := integral_sqrt_mul_sqrt_le (hi ((hf.mul hg).pow 2)) (hi (hh.pow 2))
    (fun x => sq_nonneg _) (fun x => sq_nonneg _)
  simp only [Pi.pow_apply, Pi.mul_apply] at hpair
  simp only [Real.sqrt_sq_eq_abs, abs_of_nonneg (mul_nonneg (hf0 _) (hg0 _)),
    abs_of_nonneg (hh0 _)] at hpair
  apply hpair.trans
  have hb := mul_le_mul (Real.sqrt_le_sqrt hfg16) (Real.sqrt_le_sqrt hH)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.sqrt_sq hB] at hb
  norm_num at hb
  exact hb

/-- Uniform even-coordinate-weighted Hessian energy, with its radius degree
retained. The constant is independent of dimension, entropy and coordinate count. -/
theorem IsStrongSplittingMap.coordinate_hessian_energy_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) (n : ℕ)
    (hsmall : δ ≤ (min ε (8 * (n + 1 : ℝ))⁻¹) ^ 2 / 2) (i j : Fin k) :
    (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), ∫ x,
      normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (y i t) x) *
        y j t x ^ (2 * n + 2) ∂conjugateKernelMeasure S.base.metric K T z t) ≤
      (64 * (n + 1 : ℝ) * (n + 2) / ε) * (16 * (n + 1 : ℝ) / ε) ^ n * r ^ (2 * n + 2) := by
  let η := min ε (8 * (n + 1 : ℝ))⁻¹
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T z t
  let Q := fun t => normGradSqFun (g t) (y i t)
  let P := fun t => normGradSqFun (g t) (y j t)
  let R := r ^ 2 / ε
  let C := 16 * (n + 1 : ℝ) / ε
  let L := C * r ^ 2
  have hε0 := hε.1
  have hR : 0 ≤ R := by positivity
  have hL : 0 ≤ L := by positivity
  have hη0 : 0 < η := lt_min hε.1 (by positivity)
  have hηε : η ≤ ε := min_le_left _ _
  have hη1 : η < 1 := hηε.trans_lt hε.2
  have hηsq : η ^ 2 ≤ η := by nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
  have hδη : δ ≤ η := by linarith only [hsmall, hηsq, hη0]
  have hδε := hδη.trans hηε
  have hδ1 : δ ≤ 1 := hδη.trans hη1.le
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have hsubi := Ioo_subset_Ioo hstart hend
  have horder := splitting_time_order (T := T) hε.1 hε.2 hr
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans horder.2.le⟩
  have hηband : Icc s d ⊆ Icc (splittingStart T η r) (splittingEnd T η r) :=
    Icc_subset_Icc
      (sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hη0 hηε) (sq_nonneg r)) T)
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hηε (sq_nonneg r)) T)
  have hp : 8 * (n + 1 : ℝ) ≤ η⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ hη0 (min_le_right ε (8 * (n + 1 : ℝ))⁻¹)
  have hsmooth (l : Fin k) (t : ℝ) (ht : t ∈ Icc s d) : ContMDiff I 𝓘(ℝ) ∞ (y l t) :=
    contMDiffOn_univ.mp ((hy.smooth l).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨hsub ht, mem_univ x⟩))
  have hprob (t : ℝ) (ht : t ∈ Icc s d) : IsProbabilityMeasure (ν t) :=
    hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb z
  have hgrad4 (l : Fin k) (t : ℝ) (ht : t ∈ Icc s d) :
      (∫ x, normGradSqFun (g t) (y l t) x ^ 4 ∂ν t) ≤ 16 := by
    have hh := hy.gradient_energy_moment_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier
      hδ ⟨hη0, hη1⟩ hsmall hr (hηband ht) (m := 4) (by omega)
      (by push_cast; nlinarith only [hp, Nat.cast_nonneg (α := ℝ) n]) l
    apply hh.trans
    have hb := pow_le_pow_left₀ (show 0 ≤ 1 + δ by positivity)
      (show 1 + δ ≤ 2 by linarith only [hδ1]) 4
    norm_num at hb
    exact hb
  have hcoord (m : ℕ) (hm : m ≤ n + 1) (t : ℝ) (ht : t ∈ Icc s d) :
      (∫ x, y j t x ^ (4 * m) ∂ν t) ≤ L ^ (2 * m) := by
    let := hprob t ht
    rcases m with _ | m
    · simp
    have hmreal : (m + 1 : ℝ) ≤ n + 1 := by exact_mod_cast hm
    have hmp : 2 * ((2 * (m + 1) : ℕ) : ℝ) ≤ η⁻¹ := by
      push_cast
      nlinarith only [hp, hmreal, Nat.cast_nonneg (α := ℝ) n]
    have hh := hy.even_moment_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier
      hδ ⟨hη0, hη1⟩ hsmall hr (hηband ht) (m := 2 * (m + 1)) (by omega) hmp j
    have hτ0 : 0 ≤ T - t := sub_nonneg.mpr (htime ht).2
    have hτ : T - t ≤ R := by
      have hh := ht.1
      dsimp only [s, splittingStart, R] at hh ⊢
      rw [div_eq_mul_inv]
      nlinarith only [hh]
    have hcoef0 : 0 ≤ 4 * (m + 1 : ℝ) - 1 := by
      nlinarith only [Nat.cast_nonneg (α := ℝ) m]
    have hcoef : 2 * (4 * (m + 1 : ℝ) - 1) * (1 + δ) ≤ 16 * (n + 1) := by
      nlinarith only [mul_nonneg hcoef0 (sub_nonneg.mpr hδ1), hmreal]
    have hbase : 2 * (2 * ((2 * (m + 1) : ℕ) : ℝ) - 1) * (T - t) * (1 + δ) ≤ L := by
      push_cast
      calc
        _ = (2 * (4 * (m + 1 : ℝ) - 1) * (1 + δ)) * (T - t) := by ring
        _ ≤ (16 * (n + 1 : ℝ)) * R := mul_le_mul hcoef hτ hτ0 (by positivity)
        _ = L := by dsimp only [L, C, R]; ring
    have hb := pow_le_pow_left₀
      (show 0 ≤ 2 * (2 * ((2 * (m + 1) : ℕ) : ℝ) - 1) * (T - t) * (1 + δ) by
        push_cast
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by nlinarith only [hcoef0])) hτ0)
          (by positivity)) hbase (2 * (m + 1))
    have he : 2 * (2 * (m + 1)) = 4 * (m + 1) := by omega
    simpa only [he] using hh.trans hb
  have hpow (v : ℝ) (m : ℕ) : (v ^ (2 * m)) ^ 2 = v ^ (4 * m) := by
    rw [← pow_mul]
    congr 1
    omega
  have hBpow (m : ℕ) : (L ^ m) ^ 2 = L ^ (2 * m) := by
    rw [← pow_mul]
    congr 1
    omega
  have hsource (t : ℝ) (ht : t ∈ Icc s d) :
      (∫ x, Q t x * y j t x ^ (2 * n) * P t x ∂ν t) ≤ 4 * L ^ n := by
    let := hprob t ht
    have hh := triple_integral_le (μ := ν t) (h := fun x => y j t x ^ (2 * n))
      (normGradSqFun_contMDiff (g t) (hsmooth i t ht)).continuous
      (normGradSqFun_contMDiff (g t) (hsmooth j t ht)).continuous
      ((hsmooth j t ht).continuous.pow (2 * n))
      (fun x => normGradSqFun_nonneg _ _ _) (fun x => normGradSqFun_nonneg _ _ _)
      (fun x => by simpa only [pow_mul] using pow_nonneg (sq_nonneg (y j t x)) n)
      (pow_nonneg hL n) (hgrad4 i t ht) (hgrad4 j t ht)
      (by simpa only [hpow, hBpow] using hcoord n (by omega) t ht)
    simpa only [Q, P, mul_assoc, mul_left_comm, mul_comm] using hh
  have hFs : (∫ x, Q s x * y j s x ^ (2 * n + 2) ∂ν s) ≤ 4 * L ^ (n + 1) := by
    have hs : s ∈ Icc s d := ⟨le_rfl, horder.1.le⟩
    let := hprob s hs
    have hh := triple_integral_le (μ := ν s) (h := fun x => y j s x ^ (2 * (n + 1)))
      (B := L ^ (n + 1))
      (normGradSqFun_contMDiff (g s) (hsmooth i s hs)).continuous
      (continuous_const (y := (1 : ℝ))) ((hsmooth j s hs).continuous.pow (2 * (n + 1)))
      (fun x => normGradSqFun_nonneg _ _ _) (fun _ => zero_le_one)
      (fun x => by simpa only [pow_mul] using pow_nonneg (sq_nonneg (y j s x)) (n + 1))
      (pow_nonneg hL _) (hgrad4 i s hs) (by simp)
      (by simpa only [hpow, hBpow] using hcoord (n + 1) le_rfl s hs)
    simpa only [mul_one, show 2 * (n + 1) = 2 * n + 2 by omega] using hh
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hui := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hvj := (hy.smooth j).mono (prod_mono hsub Subset.rfl)
  have hQi : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry Q) (Icc s d ×ˢ univ) :=
    contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric hui
  have hPj : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry P) (Icc s d ×ˢ univ) :=
    contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric hvj
  have hFc : ContinuousOn (fun t => ∫ x, Q t x * y j t x ^ (2 * n) * P t x ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg
      (ha.trans_lt (hstart.trans_lt (horder.1.trans horder.2))) hTb z htime _
      ((hQi.continuousOn.mul (hvj.continuousOn.pow _)).mul hPj.continuousOn)
  have hI : (∫ t in s..d, ∫ x, Q t x * y j t x ^ (2 * n) * P t x ∂ν t) ≤
      R * (4 * L ^ n) := by
    have hb := intervalIntegral.integral_mono_on horder.1.le
      (hFc.intervalIntegrable_of_Icc (μ := volume) horder.1.le) intervalIntegrable_const hsource
    rw [intervalIntegral.integral_const, smul_eq_mul] at hb
    have hlen : d - s ≤ R := by
      dsimp only [d, s, splittingEnd, splittingStart, R]
      rw [div_eq_mul_inv]
      nlinarith only [mul_nonneg hε.1.le (sq_nonneg r)]
    exact hb.trans (mul_le_mul_of_nonneg_right hlen (by positivity))
  have he := conjugate_heat_gradient_coordinate_power_energy_le S hS hK hg (ha.trans hstart)
    horder.1.le horder.2.le hTb
    (fun t ht => hflow ⟨(hsubi ht).1, ht.2.trans horder.2⟩)
    (hsub.trans hcarrier) z (y i) (y j) hui hvj
    (fun t ht x => (hy.heat i t (hsub (Ioo_subset_Icc_self ht)) x).hasDerivAt
      (Icc_mem_nhds (hsubi ht).1 (hsubi ht).2))
    (fun t ht x => (hy.heat j t (hsub (Ioo_subset_Icc_self ht)) x).hasDerivAt
      (Icc_mem_nhds (hsubi ht).1 (hsubi ht).2)) n
  have hFd0 : 0 ≤ ∫ x, Q d x * y j d x ^ (2 * n + 2) ∂ν d :=
    integral_nonneg (fun x => mul_nonneg (normGradSqFun_nonneg _ _ _)
      (by simpa only [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul]
        using pow_nonneg (sq_nonneg (y j d x)) (n + 1)))
  have hsourceI := mul_le_mul_of_nonneg_left hI (show 0 ≤ 16 * (n + 1 : ℝ) ^ 2 by positivity)
  have hraw : (∫ t in s..d, ∫ x,
      normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x) * y j t x ^ (2 * n + 2) ∂ν t) ≤
      4 * L ^ (n + 1) + 64 * (n + 1 : ℝ) ^ 2 * R * L ^ n := by
    change _ ≤ (∫ x, Q s x * y j s x ^ (2 * n + 2) ∂ν s) -
      (∫ x, Q d x * y j d x ^ (2 * n + 2) ∂ν d) +
      16 * (n + 1 : ℝ) ^ 2 * (∫ t in s..d, ∫ x, Q t x * y j t x ^ (2 * n) * P t x ∂ν t) at he
    nlinarith only [he, hFs, hFd0, hsourceI]
  apply hraw.trans_eq
  dsimp only [L, C, R]
  rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul]
  simp only [pow_succ, mul_pow, div_eq_mul_inv]
  ring

end RicciFlow.Bamler.Structure
