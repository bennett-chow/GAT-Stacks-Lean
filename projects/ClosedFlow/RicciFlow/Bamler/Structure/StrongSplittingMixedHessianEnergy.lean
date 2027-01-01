/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingGradientHessianEnergy
import RicciFlow.Geometry.Flow.RicciFlow.ConjugateHeatMixedGradientPowers
import RicciFlow.MeasureTheory.Integral.SqrtProducts

/-! # Uniform mixed gradient-weighted Hessian energy

The actual mixed energy inequality, diagonal dissipation and gradient
moments prove the unweighted even-power uniform bound for any pair of
strong coordinates in Bamler III `eq_nab2yypealphC`. All radii and
coincident coordinate indices are included.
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

/-- A uniform mixed Hessian bound with explicit exponent-dependent tolerance.
No entropy or distinctness hypothesis is needed. The energy is radius invariant. -/
theorem IsStrongSplittingMap.mixed_gradient_hessian_energy_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) (n : ℕ)
    (hsmall : δ ≤ (min ε (4 * (n + 2 : ℝ))⁻¹) ^ 2 / 2) (i j : Fin k) :
    (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), ∫ x,
      normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (y i t) x) *
        normGradSqFun (S.base.metric t) (y j t) x ^ (n + 2)
        ∂conjugateKernelMeasure S.base.metric K T z t) ≤
      ((1 + δ) ^ (n + 3) + (n + 2 : ℝ) * (1 + δ) ^ 2 + (1 + δ) ^ (2 * n + 4)) / 2 := by
  let η := min ε (4 * (n + 2 : ℝ))⁻¹
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T z t
  let Q := fun t => normGradSqFun (g t) (y i t)
  let P := fun t => normGradSqFun (g t) (y j t)
  let H := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x)
  let JH := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (y j t) x)
  have hη0 : 0 < η := lt_min hε.1 (by positivity)
  have hηε : η ≤ ε := min_le_left _ _
  have hη1 : η < 1 := hηε.trans_lt hε.2
  have hηsq : η ^ 2 ≤ η := by nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
  have hδη : δ ≤ η := by linarith only [hsmall, hηsq, hη0]
  have hδε := hδη.trans hηε
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have hsubi := Ioo_subset_Ioo hstart hend
  have horder := splitting_time_order (T := T) hε.1 hε.2 hr
  have he := conjugate_heat_mixed_gradient_power_energy_le S hS hK hg (ha.trans hstart)
    horder.1.le horder.2.le hTb
    (fun t ht => hflow ⟨(hsubi ht).1, ht.2.trans horder.2⟩)
    (hsub.trans hcarrier) z (y i) (y j)
    ((hy.smooth i).mono (prod_mono hsub Subset.rfl))
    ((hy.smooth j).mono (prod_mono hsub Subset.rfl))
    (fun t ht x => (hy.heat i t (hsub (Ioo_subset_Icc_self ht)) x).hasDerivAt
      (Icc_mem_nhds (hsubi ht).1 (hsubi ht).2))
    (fun t ht x => (hy.heat j t (hsub (Ioo_subset_Icc_self ht)) x).hasDerivAt
      (Icc_mem_nhds (hsubi ht).1 (hsubi ht).2)) n
  have hsη : s ∈ Icc (splittingStart T η r) (splittingEnd T η r) := by
    refine ⟨?_, ?_⟩
    · exact sub_le_sub_left
        (mul_le_mul_of_nonneg_right (inv_anti₀ hη0 hηε) (sq_nonneg r)) T
    · exact horder.1.le.trans (sub_le_sub_left
        (mul_le_mul_of_nonneg_right hηε (sq_nonneg r)) T)
  have hp : 4 * (n + 2 : ℝ) ≤ η⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ hη0 (min_le_right ε (4 * (n + 2 : ℝ))⁻¹)
  have hQm : (∫ x, Q s x ^ 2 ∂ν s) ≤ (1 + δ) ^ 2 :=
    hy.gradient_energy_moment_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier
      hδ ⟨hη0, hη1⟩ hsmall hr hsη (m := 2) (by omega)
      (by push_cast; nlinarith only [hp, Nat.cast_nonneg (α := ℝ) n]) i
  have hPm : (∫ x, P s x ^ (2 * (n + 2)) ∂ν s) ≤ (1 + δ) ^ (2 * (n + 2)) :=
    hy.gradient_energy_moment_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier
      hδ ⟨hη0, hη1⟩ hsmall hr hsη (m := 2 * (n + 2)) (by omega)
      (by push_cast; nlinarith only [hp]) j
  have hsδ := hsub (show s ∈ Icc s d from ⟨le_rfl, horder.1.le⟩)
  have hsmooth (l : Fin k) : ContMDiff I 𝓘(ℝ) ∞ (y l s) := contMDiffOn_univ.mp
    ((hy.smooth l).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨hsδ, mem_univ x⟩))
  have hQc : Continuous (Q s) := (normGradSqFun_contMDiff (g s) (hsmooth i)).continuous
  have hPc : Continuous (P s) := (normGradSqFun_contMDiff (g s) (hsmooth j)).continuous
  let : IsProbabilityMeasure (ν s) := hK.isProbabilityMeasure_conjugate
    (ha.trans hstart) (horder.1.trans horder.2).le hTb z
  have hQi : Integrable (fun x => Q s x ^ 2) (ν s) :=
    (hQc.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hPi : Integrable (fun x => (P s x ^ (n + 2)) ^ 2) (ν s) :=
    ((hPc.pow _).pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcs := integral_sqrt_mul_sqrt_le hQi hPi (fun x => sq_nonneg _) (fun x => sq_nonneg _)
  have hQs0 (x : M) : 0 ≤ Q s x := normGradSqFun_nonneg _ _ _
  have hPs0 (x : M) : 0 ≤ P s x ^ (n + 2) := pow_nonneg (normGradSqFun_nonneg _ _ _) _
  simp only [Real.sqrt_sq_eq_abs, abs_of_nonneg (hQs0 _), abs_of_nonneg (hPs0 _)] at hcs
  have hpow (a : ℝ) : (a ^ (n + 2)) ^ 2 = a ^ (2 * (n + 2)) := by
    rw [← pow_mul]
    congr 1
    omega
  simp_rw [hpow] at hcs
  have hA : 0 ≤ 1 + δ := by linarith only [hδ]
  have hFs : (∫ x, Q s x * P s x ^ (n + 2) ∂ν s) ≤ (1 + δ) ^ (n + 3) := by
    apply hcs.trans
    have hb := mul_le_mul (Real.sqrt_le_sqrt hQm) (Real.sqrt_le_sqrt hPm)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.sqrt_sq hA, ← hpow, Real.sqrt_sq (pow_nonneg hA _)] at hb
    convert hb using 1
    rw [show n + 3 = (n + 2) + 1 by omega, pow_succ]
    ring
  have hmin : η ≤ min ε (4 : ℝ)⁻¹ := min_le_min le_rfl
    (inv_anti₀ (by norm_num) (by nlinarith only [Nat.cast_nonneg (α := ℝ) n]))
  have hsmall0 : δ ≤ (min ε (4 : ℝ)⁻¹) ^ 2 / 2 :=
    hsmall.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hη0.le hmin 2) (by norm_num))
  have hC : (∫ t in s..d, ∫ x, H t x * Q t x ∂ν t) ≤ (1 + δ) ^ 2 / 4 := by
    simpa only [Nat.cast_zero, zero_add, pow_one, mul_comm, show (2:ℝ)*2=4 by norm_num] using
      hy.diagonal_gradient_hessian_energy_le hS hK hg ha hTb hflow hcarrier hδ hε hr 0
        (by simpa only [Nat.cast_zero, zero_add, show (2:ℝ)*2=4 by norm_num] using hsmall0) i
  have hden : (2 * ((2 * n + 2 : ℕ) + 2 : ℝ)) = 4 * (n + 2 : ℝ) := by
    push_cast
    ring
  have hsmallD : δ ≤ (min ε (2 * ((2 * n + 2 : ℕ) + 2 : ℝ))⁻¹) ^ 2 / 2 := by
    rw [hden]
    exact hsmall
  have hD : (∫ t in s..d, ∫ x, JH t x * P t x ^ (2 * n + 3) ∂ν t) ≤
      (1 + δ) ^ (2 * n + 4) / (4 * (n + 2 : ℝ)) := by
    have hh := hy.diagonal_gradient_hessian_energy_le hS hK hg ha hTb hflow hcarrier
      hδ hε hr (2 * n + 2) hsmallD j
    rw [hden] at hh
    simpa only [Nat.add_assoc, Nat.reduceAdd, mul_comm] using hh
  have hB0 : 0 ≤ ∫ t in s..d, ∫ x, Q t x * P t x ^ (n + 1) * JH t x ∂ν t :=
    intervalIntegral.integral_nonneg horder.1.le (fun t _ => integral_nonneg (fun x =>
      mul_nonneg (mul_nonneg (normGradSqFun_nonneg _ _ _)
        (pow_nonneg (normGradSqFun_nonneg _ _ _) _)) (normSq0S_nonneg _ _ _ _)))
  have hFd0 : 0 ≤ ∫ x, Q d x * P d x ^ (n + 2) ∂ν d :=
    integral_nonneg (fun x => mul_nonneg (normGradSqFun_nonneg _ _ _)
      (pow_nonneg (normGradSqFun_nonneg _ _ _) _))
  have hsource := mul_le_mul_of_nonneg_left (add_le_add hC hD)
    (show 0 ≤ 4 * (n + 2 : ℝ) by positivity)
  have halg : 4 * (n + 2 : ℝ) * ((1 + δ) ^ 2 / 4 +
      (1 + δ) ^ (2 * n + 4) / (4 * (n + 2 : ℝ))) =
      (n + 2 : ℝ) * (1 + δ) ^ 2 + (1 + δ) ^ (2 * n + 4) := by
    have hn : (n + 2 : ℝ) ≠ 0 := by positivity
    field_simp
  rw [halg] at hsource
  change 2 * (∫ t in s..d, ∫ x, H t x * P t x ^ (n + 2) ∂ν t) +
    2 * (n + 2 : ℝ) * (∫ t in s..d, ∫ x, Q t x * P t x ^ (n + 1) * JH t x ∂ν t) ≤
    (∫ x, Q s x * P s x ^ (n + 2) ∂ν s) - (∫ x, Q d x * P d x ^ (n + 2) ∂ν d) +
    4 * (n + 2 : ℝ) * ((∫ t in s..d, ∫ x, H t x * Q t x ∂ν t) +
      ∫ t in s..d, ∫ x, JH t x * P t x ^ (2 * n + 3) ∂ν t) at he
  change (∫ t in s..d, ∫ x, H t x * P t x ^ (n + 2) ∂ν t) ≤ _
  have hBmul := mul_nonneg (show 0 ≤ 2 * (n + 2 : ℝ) by positivity) hB0
  linarith only [he, hBmul, hFd0, hFs, hsource]

end RicciFlow.Bamler.Structure
