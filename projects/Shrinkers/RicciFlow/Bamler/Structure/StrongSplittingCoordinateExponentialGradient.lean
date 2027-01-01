/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingCoordinateGradientFourth
import RicciFlow.Bamler.Structure.WeightedInnerSlab
import RicciFlow.Analysis.Heat.Evolving.ProductEnergy

/-! # Exponential coordinate-gradient product energy

The coordinate contribution to the weighted radial gradient bound in
Bamler III, arXiv:2009.03243v2, `eq_nabq2_bound_C`, with actual exponential
mass and fourth moments on the original closed epsilon band.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual weighted coordinate-gradient product energy, including dimension zero
and an empty splitting family, with its homogeneous fourth radius degree. -/
theorem IsStrongSplittingMap.coordinate_gradient_sum_exp_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) T ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hsmall : δ ≤ (min ε (1 / 8)) ^ 2 / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / 4)) :
    let F := fun t => ∫ x,
      (∑ i : Fin k, normGradSqFun (S.base.metric t) (y i t) x) *
        (∑ l : Fin k, y l t x ^ 2) *
        Real.exp (α * kernelPotential S.base.metric K t T z x)
          ∂conjugateKernelMeasure S.base.metric K T z t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        56 * (k : ℝ) ^ 2 * Real.sqrt (Real.exp (11 * (Module.finrank ℝ E : ℝ))) *
          r ^ 4 / ε ^ 2 := by
  classical
  dsimp only
  by_cases hn : Module.finrank ℝ E = 0
  · simp only [normGradSqFun_eq_zero_of_finrank_eq_zero hn,
      Finset.sum_const_zero, zero_mul, integral_zero, intervalIntegral.integral_zero]
    exact ⟨integrableOn_zero, by positivity⟩
  let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
  let η := min ε (1 / 8 : ℝ)
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T z t
  let Q := fun (i : Fin k) t x => normGradSqFun (g t) (y i t) x
  let F := fun t x => (∑ i, Q i t x) * (∑ l, y l t x ^ 2)
  let w := fun t x => Real.exp (α * kernelPotential g K t T z x)
  let C := Real.exp (11 * (Module.finrank ℝ E : ℝ))
  have hε0 := hε.1
  have hη0 : 0 < η := lt_min hε.1 (by norm_num)
  have hηε : η ≤ ε := min_le_left _ _
  have hη1 : η < 1 := hηε.trans_lt hε.2
  have hηsq : η ^ 2 ≤ η := by
    nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
  have hδhalf : δ ≤ ε / 2 := by linarith only [hsmall, hηsq, hηε]
  have hδε : δ ≤ ε := by linarith only [hδhalf, hε.1]
  have hδ1 : δ < 1 := hδε.trans_lt hε.2
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have ho := splitting_time_order (T := T) hε.1 hε.2 hr
  have hoδ := splitting_time_order (T := T) hδ hδ1 hr
  have hcarrierδ : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier :=
    (Icc_subset_Icc le_rfl hoδ.2.le).trans hcarrier
  have hK' := hK.restrict hg ha (hoδ.1.trans hoδ.2) hTb
  have hg' := hg.mono ha hTb
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans ho.2.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hQc (i : Fin k) : ContinuousOn (Function.uncurry (Q i)) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric
      ((hy.smooth i).mono (prod_mono hsub Subset.rfl))).continuousOn
  have hyc (l : Fin k) : ContinuousOn (Function.uncurry (y l)) (Icc s d ×ˢ univ) :=
    ((hy.smooth l).mono (prod_mono hsub Subset.rfl)).continuousOn
  have hFc : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ) :=
    (continuousOn_finsetSum Finset.univ (fun i _ => hQc i)).mul
      (continuousOn_finsetSum Finset.univ (fun l _ => (hyc l).pow 2))
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb z).mono
    (prod_mono (show Icc s d ⊆ Ico a T from
      fun t ht => ⟨ha.trans (hsub ht).1, ht.2.trans_lt ho.2⟩) Subset.rfl)
  have hw : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hf.continuousOn)
  have hprod0 (t : ℝ) (x : M) : 0 ≤ F t x * w t x :=
    mul_nonneg (mul_nonneg (Finset.sum_nonneg (fun i _ => normGradSqFun_nonneg _ _ _))
      (Finset.sum_nonneg (fun l _ => sq_nonneg _))) (Real.exp_pos _).le
  have hcs := abs_product_time_integrable_and_le_sqrt_energies hK hg
    (ha.trans hstart) ho.1.le ho.2 hTb z F w hFc hw
  simp only [abs_of_nonneg (hprod0 _ _)] at hcs
  have hfourth := hy.coordinate_gradient_sum_fourth_integrable_and_le hS hK hg ha hTb
    hflow hcarrierδ hδ hε hr hsmall
  let R := Real.sqrt (r ^ 2 / ε)
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R ^ 2 = r ^ 2 / ε := Real.sq_sqrt (by positivity)
  have hinv : 2 / ε ≤ δ⁻¹ := by
    have hh := inv_anti₀ hδ hδhalf
    convert hh using 1
    ring
  have houter : splittingStart T δ r ≤ T - 2 * R ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hinv (sq_nonneg r)
    rw [hR2]
    dsimp only [splittingStart]
    have he : (2 / ε) * r ^ 2 = 2 * (r ^ 2 / ε) := by ring
    rw [he] at hh
    linarith only [hh]
  have hw2 (t : ℝ) (x : M) : w t x ^ 2 =
      Real.exp (2 * α * kernelPotential g K t T z x) := by
    dsimp only [w]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hmass (t : ℝ) (ht : t ∈ Icc s d) : (∫ x, w t x ^ 2 ∂ν t) ≤ C := by
    have hinner : t ∈ Ico (T - (19 / 10) * R ^ 2) T := by
      refine ⟨?_, ht.2.trans_lt ho.2⟩
      rw [hR2]
      have hh := ht.1
      dsimp only [s, splittingStart] at hh
      rw [show ε⁻¹ * r ^ 2 = r ^ 2 / ε by ring] at hh
      nlinarith only [hh, div_nonneg (sq_nonneg r) hε.1.le]
    have hm := integral_exp_kernelPotential_le_on_inner_slab S hS hflow hcarrier hg' hK'
      houter hRpos le_rfl hinner z (α := 2 * α)
      ⟨by linarith only [hα.1], by linarith only [hα.2]⟩
    simp_rw [hw2]
    apply hm.trans (Real.exp_le_exp.mpr ?_)
    have hh := mul_le_mul_of_nonneg_left (show 2 * α ≤ 1 by linarith only [hα.2])
      (show 0 ≤ 11 * (Module.finrank ℝ E : ℝ) by positivity)
    simpa only [mul_one] using hh
  have hWc : ContinuousOn (fun t => ∫ x, w t x ^ 2 ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg
      ((ha.trans hstart).trans_lt (ho.1.trans ho.2)) hTb z htime _ (hw.pow 2)
  have hlen : d - s ≤ r ^ 2 / ε := by
    dsimp only [s, d, splittingStart, splittingEnd]
    rw [div_eq_mul_inv]
    nlinarith only [mul_nonneg hε.1.le (sq_nonneg r)]
  have hmassTime : (∫ t in s..d, ∫ x, w t x ^ 2 ∂ν t) ≤ (r ^ 2 / ε) * C := by
    have hb := intervalIntegral.integral_mono_on (μ := volume) ho.1.le
      (hWc.intervalIntegrable_of_Icc ho.1.le) (intervalIntegrable_const (c := C)) hmass
    rw [intervalIntegral.integral_const, smul_eq_mul] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hlen (Real.exp_pos _).le)
  refine ⟨hcs.1, hcs.2.trans ?_⟩
  have hb := mul_le_mul (Real.sqrt_le_sqrt hfourth.2) (Real.sqrt_le_sqrt hmassTime)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have he : (3136 * (k : ℝ) ^ 4 * r ^ 6 / ε ^ 3) * ((r ^ 2 / ε) * C) =
      (56 * (k : ℝ) ^ 2 * r ^ 4 / ε ^ 2) ^ 2 * C := by ring
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 3136 * (k : ℝ) ^ 4 * r ^ 6 / ε ^ 3),
    he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hb
  exact hb.trans_eq (by dsimp only [C]; ring)

end RicciFlow.Bamler.Structure
