/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingCoordinateLp
import RicciFlow.Bamler.Structure.StrongSplittingGradientMoments
import RicciFlow.MeasureTheory.Integral.SqrtProducts
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # Original-band time moments for pairing weights

Actual coordinate and gradient moments control the remaining Cauchy--Schwarz
factors in Bamler III `eq_yi_nabq_naby` and `eq_nabyi_nabq_naby`.
Every final integral stays on the original closed epsilon band.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure
private theorem pairing_weight_parameters {δ ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ (min ε (1 / 8)) ^ 2 / 2) :
    let η := min ε (1 / 8)
    η ∈ Ioo (0 : ℝ) 1 ∧ δ ≤ ε ∧ δ ≤ 1 ∧ 8 ≤ η⁻¹ := by
  dsimp only
  have hη0 : 0 < min ε (1 / 8) := lt_min hε.1 (by norm_num)
  have hη1 : min ε (1 / 8) < 1 := (min_le_left _ _).trans_lt hε.2
  have hηsq : (min ε (1 / 8)) ^ 2 ≤ min ε (1 / 8) := by
    nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
  have hδη : δ ≤ min ε (1 / 8) := by linarith only [hsmall, hηsq, hη0]
  refine ⟨⟨hη0, hη1⟩, hδη.trans (min_le_left _ _), hδη.trans hη1.le, ?_⟩
  simpa using inv_anti₀ hη0 (min_le_right ε (1 / 8))

private theorem pairing_weight_band_subset {T δ ε r : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε) :
    Icc (splittingStart T ε r) (splittingEnd T ε r) ⊆
      Icc (splittingStart T δ r) (splittingEnd T δ r) :=
  Icc_subset_Icc
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T)
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T)

private theorem pairing_weight_time_bound {T ε r C : ℝ} {F : ℝ → ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) (hC : 0 ≤ C)
    (hF : ContinuousOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)))
    (hb : ∀ t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r), F t ≤ C) :
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤ C * r ^ 2 / ε := by
  have ho := splitting_time_order (T := T) hε.1 hε.2 hr
  have hlen : splittingEnd T ε r - splittingStart T ε r ≤ r ^ 2 / ε := by
    dsimp only [splittingStart, splittingEnd]
    rw [div_eq_mul_inv]
    nlinarith only [mul_nonneg hε.1.le (sq_nonneg r)]
  have hh := intervalIntegral.integral_mono_on (μ := volume) ho.1.le
    (hF.intervalIntegrable_of_Icc ho.1.le) (intervalIntegrable_const (c := C)) hb
  rw [intervalIntegral.integral_const, smul_eq_mul] at hh
  refine ⟨hF.integrableOn_Icc, hh.trans ?_⟩
  calc
    _ ≤ (r ^ 2 / ε) * C := mul_le_mul_of_nonneg_right hlen hC
    _ = C * r ^ 2 / ε := by ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The coordinate fourth power times squared gradient has an integrable time
trace bounded with its natural sixth radius degree. -/
theorem IsStrongSplittingMap.coordinate_fourth_gradient_time_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hsmall : δ ≤ (min ε (1 / 8)) ^ 2 / 2) (i j : Fin k) :
    let F := fun t => ∫ x, y i t x ^ 4 * normGradSqFun (S.base.metric t) (y j t) x
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        1568 * r ^ 6 / ε ^ 3 := by
  let η := min ε (1 / 8)
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T p t
  obtain ⟨hη, hδε, hδ1, h8⟩ := pairing_weight_parameters hε hsmall
  have ho := splitting_time_order (T := T) hε.1 hε.2 hr
  have hsub := pairing_weight_band_subset (T := T) (r := r) hδ hδε
  have hηband := pairing_weight_band_subset (T := T) (r := r) hη.1 (min_le_left ε (1 / 8))
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans ho.2.le⟩
  have haT : a < T := (htime ⟨le_rfl, ho.1.le⟩).1.trans_lt (ho.1.trans ho.2)
  have hys (l : Fin k) := (hy.smooth l).mono (prod_mono hsub Subset.rfl)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  let U := r ^ 2 / ε
  have hU : 0 ≤ U := div_nonneg (sq_nonneg r) hε.1.le
  let Q := fun t x => normGradSqFun (g t) (y j t) x
  let F := fun t => ∫ x, y i t x ^ 4 * Q t x ∂ν t
  have hQ : ContinuousOn (Function.uncurry Q) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric (hys j)).continuousOn
  have hY : ContinuousOn (Function.uncurry (y i)) (Icc s d ×ˢ univ) := (hys i).continuousOn
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => y i t x ^ 4 * Q t x) ((hY.pow 4).mul hQ)
  have hp (t : ℝ) (ht : t ∈ Icc s d) : F t ≤ 1568 * U ^ 2 := by
    let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hYi : Continuous (y i t) := continuousOn_univ.mp (hY.uncurry_left t ht)
    have hQi : Continuous (Q t) := continuousOn_univ.mp (hQ.uncurry_left t ht)
    have hi {f : M → ℝ} (hf : Continuous f) : Integrable f (ν t) :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hQ2 : (∫ x, Q t x ^ 2 ∂ν t) ≤ 4 := by
      have hh := hy.gradient_energy_moment_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier
        hδ hη hsmall hr (hηband ht) (m := 2) (by omega) (by norm_num; linarith only [h8]) j
      apply hh.trans
      nlinarith only [mul_nonneg (show 0 ≤ 1 + δ by positivity) (sub_nonneg.mpr hδ1), hδ1]
    have hY8 : (∫ x, (y i t x ^ 4) ^ 2 ∂ν t) ≤ (28 * U) ^ 4 := by
      have hh := hy.even_moment_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier
        hδ hη hsmall hr (hηband ht) (m := 4) (by omega) (by norm_num; exact h8) i
      have hτ0 : 0 ≤ T - t := sub_nonneg.mpr (htime ht).2
      have hτU : T - t ≤ U := by
        have hleft := ht.1
        dsimp only [s, splittingStart] at hleft
        dsimp only [U]
        rw [div_eq_mul_inv]
        linarith only [hleft]
      have hbase : 2 * (2 * (4 : ℝ) - 1) * (T - t) * (1 + δ) ≤ 28 * U := by
        nlinarith only [mul_nonneg hτ0 (sub_nonneg.mpr hδ1), hτU]
      have hb := pow_le_pow_left₀ (by positivity :
        0 ≤ 2 * (2 * (4 : ℝ) - 1) * (T - t) * (1 + δ)) hbase 4
      simpa only [← pow_mul] using hh.trans hb
    have hY4 (x : M) : 0 ≤ y i t x ^ 4 := by positivity
    have hQ0 (x : M) : 0 ≤ Q t x := normGradSqFun_nonneg (g t) (y j t) x
    have hcs := integral_sqrt_mul_sqrt_le (hi ((hYi.pow 4).pow 2)) (hi (hQi.pow 2))
      (fun x => sq_nonneg _) (fun x => sq_nonneg _)
    simp only [Pi.pow_apply, Real.sqrt_sq (hY4 _), Real.sqrt_sq (hQ0 _)] at hcs
    have hroot : Real.sqrt ((28 * U) ^ 4) = 784 * U ^ 2 := by
      rw [show (28 * U) ^ 4 = ((28 * U) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
      ring
    calc
      F t ≤ Real.sqrt (∫ x, (y i t x ^ 4) ^ 2 ∂ν t) *
          Real.sqrt (∫ x, Q t x ^ 2 ∂ν t) := hcs
      _ ≤ Real.sqrt ((28 * U) ^ 4) * Real.sqrt 4 :=
        mul_le_mul (Real.sqrt_le_sqrt hY8) (Real.sqrt_le_sqrt hQ2)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = 1568 * U ^ 2 := by
        rw [hroot, show Real.sqrt (4 : ℝ) = 2 by norm_num]
        ring
  have hb := pairing_weight_time_bound hε hr (by positivity) hFc hp
  refine ⟨hb.1, hb.2.trans_eq ?_⟩
  dsimp only [U]
  ring

/-- The cube of the actual squared gradient has an integrable time trace
bounded uniformly with its natural second radius degree. -/
theorem IsStrongSplittingMap.gradient_cube_time_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hsmall : δ ≤ (min ε (1 / 8)) ^ 2 / 2) (i : Fin k) :
    let F := fun t => ∫ x, normGradSqFun (S.base.metric t) (y i t) x ^ 3
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        8 * r ^ 2 / ε := by
  let η := min ε (1 / 8)
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T p t
  obtain ⟨hη, hδε, hδ1, h8⟩ := pairing_weight_parameters hε hsmall
  have ho := splitting_time_order (T := T) hε.1 hε.2 hr
  have hsub := pairing_weight_band_subset (T := T) (r := r) hδ hδε
  have hηband := pairing_weight_band_subset (T := T) (r := r) hη.1 (min_le_left ε (1 / 8))
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans ho.2.le⟩
  have haT : a < T := (htime ⟨le_rfl, ho.1.le⟩).1.trans_lt (ho.1.trans ho.2)
  have hys (l : Fin k) := (hy.smooth l).mono (prod_mono hsub Subset.rfl)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  let Q := fun t x => normGradSqFun (g t) (y i t) x
  let F := fun t => ∫ x, Q t x ^ 3 ∂ν t
  have hQ : ContinuousOn (Function.uncurry Q) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric (hys i)).continuousOn
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime
      (fun t x => Q t x ^ 3) (hQ.pow 3)
  have hp (t : ℝ) (ht : t ∈ Icc s d) : F t ≤ 8 := by
    have hh := hy.gradient_energy_moment_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier
      hδ hη hsmall hr (hηband ht) (m := 3) (by omega) (by norm_num; linarith only [h8]) i
    have hbase : 1 + δ ≤ 2 := by linarith only [hδ1]
    have hb := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + δ) hbase 3
    norm_num at hb
    exact hh.trans hb
  exact pairing_weight_time_bound hε hr (by norm_num) hFc hp

end RicciFlow.Bamler.Structure
