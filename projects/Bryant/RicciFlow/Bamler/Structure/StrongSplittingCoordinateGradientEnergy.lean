/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingGradientMoments
import RicciFlow.Bamler.Structure.StrongSplittingCoordinateLp
import RicciFlow.MeasureTheory.Integral.SqrtProducts
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # Uniform summed coordinate-gradient energy

Fourth coordinate and gradient moments control the coordinate-gradient term
in the canonical almost-radial function, Bamler III `eq_nabq2_bound_C`.
All functions remain on their original strong-splitting time band.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The product of summed squared coordinates and gradient lengths has a
uniform time integral with its exact radius degree and coordinate count. -/
theorem IsStrongSplittingMap.coordinate_gradient_sum_energy_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hsmall : δ ≤ (min ε (1 / 4)) ^ 2 / 2) :
    let F := fun t => ∫ x,
      (∑ i : Fin k, normGradSqFun (S.base.metric t) (y i t) x) *
        (∑ j : Fin k, y j t x ^ 2) ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        24 * (k : ℝ) ^ 2 * r ^ 4 / ε ^ 2 := by
  classical
  let η := min ε (1 / 4)
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T p t
  let Q := fun (i : Fin k) t x => normGradSqFun (g t) (y i t) x
  let F := fun t => ∫ x, (∑ i, Q i t x) * (∑ j, y j t x ^ 2) ∂ν t
  let U := r ^ 2 / ε
  have hε0 := hε.1
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hη0 : 0 < η := lt_min hε.1 (by norm_num)
  have hηε : η ≤ ε := min_le_left _ _
  have hη1 : η < 1 := hηε.trans_lt hε.2
  have hηsq : η ^ 2 ≤ η := by
    nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
  have hδη : δ ≤ η := by linarith only [hsmall, hηsq, hη0]
  have hδε := hδη.trans hηε
  have hδ1 : δ ≤ 1 := hδη.trans hη1.le
  have h4 : (4 : ℝ) ≤ η⁻¹ := by
    simpa using inv_anti₀ hη0 (min_le_right ε (1 / 4))
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have hηband : Icc s d ⊆ Icc (splittingStart T η r) (splittingEnd T η r) :=
    Icc_subset_Icc
      (sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hη0 hηε) (sq_nonneg r)) T)
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hηε (sq_nonneg r)) T)
  have horder := splitting_time_order (T := T) hε.1 hε.2 hr
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans horder.2.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hQc (i : Fin k) : ContinuousOn (Function.uncurry (Q i)) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric
      ((hy.smooth i).mono (prod_mono hsub Subset.rfl))).continuousOn
  have hyc (j : Fin k) : ContinuousOn (Function.uncurry (y j)) (Icc s d ×ˢ univ) :=
    ((hy.smooth j).mono (prod_mono hsub Subset.rfl)).continuousOn
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg
      ((ha.trans hstart).trans_lt (horder.1.trans horder.2)) hTb p htime
      (fun t x => (∑ i, Q i t x) * (∑ j, y j t x ^ 2))
      ((continuousOn_finsetSum Finset.univ (fun i _ => hQc i)).mul
        (continuousOn_finsetSum Finset.univ (fun j _ => (hyc j).pow 2)))
  have hp (t : ℝ) (ht : t ∈ Icc s d) : F t ≤ 24 * (k : ℝ) ^ 2 * U := by
    let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hQi (i : Fin k) : Continuous (Q i t) :=
      continuousOn_univ.mp ((hQc i).uncurry_left t ht)
    have hyi (j : Fin k) : Continuous (y j t) :=
      continuousOn_univ.mp ((hyc j).uncurry_left t ht)
    have hi {f : M → ℝ} (hf : Continuous f) : Integrable f (ν t) :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hQ2 (i : Fin k) : (∫ x, Q i t x ^ 2 ∂ν t) ≤ 4 := by
      have hh := hy.gradient_energy_moment_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier
        hδ ⟨hη0, hη1⟩ hsmall hr (hηband ht) (m := 2) (by omega) (by norm_num; exact h4) i
      apply hh.trans
      nlinarith only [mul_nonneg (show 0 ≤ 1 + δ by positivity) (sub_nonneg.mpr hδ1), hδ1]
    have hY4 (j : Fin k) : (∫ x, (y j t x ^ 2) ^ 2 ∂ν t) ≤ (12 * U) ^ 2 := by
      have hh := hy.even_moment_le_on_epsilon_band hS hK hg ha hTb hflow hcarrier
        hδ ⟨hη0, hη1⟩ hsmall hr (hηband ht) (m := 2) (by omega) (by norm_num; exact h4) j
      have hτ0 : 0 ≤ T - t := sub_nonneg.mpr (htime ht).2
      have hτU : T - t ≤ U := by
        have hh := ht.1
        dsimp only [s, splittingStart] at hh
        dsimp only [U]
        rw [div_eq_mul_inv]
        linarith only [hh]
      have hbase : 2 * (2 * (2 : ℝ) - 1) * (T - t) * (1 + δ) ≤ 12 * U := by
        nlinarith only [mul_nonneg hτ0 (sub_nonneg.mpr hδ1), hτU]
      have hb := pow_le_pow_left₀ (by positivity :
        0 ≤ 2 * (2 * (2 : ℝ) - 1) * (T - t) * (1 + δ)) hbase 2
      simpa only [← pow_mul] using hh.trans hb
    have hpair (i j : Fin k) : (∫ x, Q i t x * y j t x ^ 2 ∂ν t) ≤ 24 * U := by
      have hQ0 (x : M) : 0 ≤ Q i t x := normGradSqFun_nonneg (g t) (y i t) x
      have hh := integral_sqrt_mul_sqrt_le (hi ((hQi i).pow 2))
        (hi (((hyi j).pow 2).pow 2)) (fun x => sq_nonneg _) (fun x => sq_nonneg _)
      simp only [Pi.pow_apply, Real.sqrt_sq (hQ0 _),
        Real.sqrt_sq (sq_nonneg _)] at hh
      apply hh.trans
      have hb := mul_le_mul (Real.sqrt_le_sqrt (hQ2 i)) (Real.sqrt_le_sqrt (hY4 j))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [Real.sqrt_sq (show 0 ≤ 12 * U by positivity)] at hb
      norm_num at hb
      nlinarith only [hb]
    let G := fun (a : Fin k × Fin k) x => Q a.1 t x * y a.2 t x ^ 2
    have heq (x : M) : (∑ a : Fin k × Fin k, G a x) =
        (∑ i, Q i t x) * (∑ j, y j t x ^ 2) := by
      simp only [G, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    calc
      F t = ∫ x, ∑ a : Fin k × Fin k, G a x ∂ν t := by
        apply integral_congr_ae
        filter_upwards with x
        exact (heq x).symm
      _ = ∑ a : Fin k × Fin k, ∫ x, G a x ∂ν t :=
        integral_finsetSum Finset.univ (fun a _ => hi ((hQi a.1).mul ((hyi a.2).pow 2)))
      _ ≤ ∑ _a : Fin k × Fin k, 24 * U := Finset.sum_le_sum (fun a _ => hpair a.1 a.2)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]
        ring
  have hlen : d - s ≤ U := by
    dsimp only [s, d, splittingStart, splittingEnd, U]
    rw [div_eq_mul_inv]
    nlinarith only [mul_nonneg hε.1.le (sq_nonneg r)]
  have hb := intervalIntegral.integral_mono_on (μ := volume) horder.1.le
    (hFc.intervalIntegrable_of_Icc horder.1.le)
    (intervalIntegrable_const (c := 24 * (k : ℝ) ^ 2 * U)) hp
  rw [intervalIntegral.integral_const, smul_eq_mul] at hb
  refine ⟨hFc.integrableOn_Icc, hb.trans ?_⟩
  calc
    _ ≤ U * (24 * (k : ℝ) ^ 2 * U) := mul_le_mul_of_nonneg_right hlen (by positivity)
    _ = 24 * (k : ℝ) ^ 2 * r ^ 4 / ε ^ 2 := by dsimp only [U]; ring

end RicciFlow.Bamler.Structure
