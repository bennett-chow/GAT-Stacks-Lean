/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingCombinedExponentialHessian
import RicciFlow.Analysis.Heat.Evolving.FiniteSumAbsoluteIntegral
import RicciFlow.Analysis.Heat.Evolving.KernelRestriction

/-! # Exponentially weighted coordinate-square Hessian pair energy

The actual pair sum used in Bamler III, arXiv:2009.03243v2,
`eq_nab2_q_computation`, with exponential weight from
`Prop_properties_splitting_map`, `eq_nab2_y_y_p_e_alph`.
The homogeneous radius factor and both closed time faces are retained.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual coordinate-square Hessian pair energy is integrable and small,
with the literal pair count k². The original deltaStart..T carrier suffices;
all dimensions, empty coordinate families and both exponent endpoints are included. -/
theorem IsStrongSplittingMap.coordinate_sq_exp_hessian_sum_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) T ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hsmall : δ ≤ (min ε (1 / 32)) ^ 2 / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / 8)) :
    let F := fun t => ∫ x,
      (∑ i : Fin k, normSq0S (S.base.metric t) x 2
        (hessTensorAt (S.base.metric t) (y i t) x)) *
        (∑ l : Fin k, y l t x ^ 2) *
        Real.exp (α * kernelPotential S.base.metric K t T z x)
          ∂conjugateKernelMeasure S.base.metric K T z t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        (k : ℝ) ^ 2 * r ^ 2 *
          (Real.sqrt (strongSplittingExponentialHessianBound (Module.finrank ℝ E) ε 1) *
            Real.sqrt (2 * δ / ε + Real.sqrt (2 * δ / ε) *
              Real.sqrt ((1280 / ε) * (64 / ε) ^ 3))) := by
  classical
  dsimp only
  let η := min ε (1 / 32 : ℝ)
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T z t
  let H := fun (i : Fin k) t x => normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x)
  let v := fun (l : Fin k) t x => y l t x ^ 2
  let w := fun t x => Real.exp (α * kernelPotential g K t T z x)
  let A := strongSplittingExponentialHessianBound (Module.finrank ℝ E) ε 1
  let B := 2 * δ / ε + Real.sqrt (2 * δ / ε) * Real.sqrt ((1280 / ε) * (64 / ε) ^ 3)
  have hη0 : 0 < η := lt_min hε.1 (by norm_num)
  have hηε : η ≤ ε := min_le_left _ _
  have hη1 : η < 1 := hηε.trans_lt hε.2
  have hηsq : η ^ 2 ≤ η := by
    nlinarith only [mul_nonneg hη0.le (sub_nonneg.mpr hη1.le)]
  have hδε : δ ≤ ε := by linarith only [hsmall, hηsq, hηε, hε.1]
  have hδ1 : δ < 1 := hδε.trans_lt hε.2
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have horder := splitting_time_order (T := T) hε.1 hε.2 hr
  have horderδ := splitting_time_order (T := T) hδ hδ1 hr
  have hK' := hK.restrict hg ha (horderδ.1.trans horderδ.2) hTb
  have hg' := hg.mono ha hTb
  have htime : Icc s d ⊆ Icc a T := fun t ht =>
    ⟨ha.trans (hsub ht).1, ht.2.trans horder.2.le⟩
  have hB : Icc s d ⊆ J.carrier :=
    (Icc_subset_Icc hstart horder.2.le).trans hcarrier
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hHc (i : Fin k) : ContinuousOn (Function.uncurry (H i)) (Icc s d ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc horder.1)
      hmetric (hS.smoothMetric.metricTensor_cont.mono hB) (y i)
      ((hy.smooth i).mono (prod_mono hsub Subset.rfl))
  have hvc (l : Fin k) : ContinuousOn (Function.uncurry (v l)) (Icc s d ×ˢ univ) :=
    (((hy.smooth l).mono (prod_mono hsub Subset.rfl)).continuousOn).pow 2
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb z).mono
    (prod_mono (show Icc s d ⊆ Ico a T from
      fun t ht => ⟨ha.trans (hsub ht).1, ht.2.trans_lt horder.2⟩) Subset.rfl)
  have hw : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hf.continuousOn)
  have hFc : ContinuousOn
      (fun p : ℝ × M => (∑ i, H i p.1 p.2) * (∑ l, v l p.1 p.2) * w p.1 p.2)
      (Icc s d ×ˢ univ) :=
    ((continuousOn_finsetSum Finset.univ (fun i _ => hHc i)).mul
      (continuousOn_finsetSum Finset.univ (fun l _ => hvc l))).mul hw
  have hFi := (hK.continuousOn_conjugate_moving_integral hg
    ((ha.trans hstart).trans_lt (horder.1.trans horder.2)) hTb z htime
    (fun t x => (∑ i, H i t x) * (∑ l, v l t x) * w t x) hFc).integrableOn_Icc
      (μ := volume)
  refine ⟨hFi, ?_⟩
  let G := fun (a : Fin k × Fin k) t x => H a.1 t x * v a.2 t x * w t x
  have hGc (a : Fin k × Fin k) :
      ContinuousOn (Function.uncurry (G a)) (Icc s d ×ˢ univ) :=
    ((hHc a.1).mul (hvc a.2)).mul hw
  have hG0 (a : Fin k × Fin k) (t : ℝ) (x : M) : 0 ≤ G a t x :=
    mul_nonneg (mul_nonneg (normSq0S_nonneg _ _ _ _) (sq_nonneg _)) (Real.exp_pos _).le
  have heq (t : ℝ) (x : M) : (∑ a : Fin k × Fin k, G a t x) =
      (∑ i, H i t x) * (∑ l, v l t x) * w t x := by
    dsimp only [G]
    rw [← Finset.sum_mul]
    congr 1
    simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hpair (i l : Fin k) :
      (∫ t in s..d, ∫ x, H i t x * v l t x * w t x ∂ν t) ≤
        r ^ 2 * (Real.sqrt A * Real.sqrt B) := by
    have hh := hy.combined_rpow_exp_hessian_energy_le hS hK' hg' le_rfl le_rfl
      hflow hcarrier hδ hε hr 1 0 2 (by norm_num) (by norm_num)
      (by norm_num; exact hsmall) hα i i l
    simpa only [Real.rpow_zero, mul_one, Real.rpow_two, sq_abs,
      Nat.cast_one, Nat.cast_ofNat, one_add_one_eq_two,
      show (2 : ℕ) * 1 + 1 = 3 by norm_num,
      show (128 : ℝ) * 2 * (2 + 3) = 1280 by norm_num,
      show (32 : ℝ) * 2 = 64 by norm_num] using hh
  have hsum := moving_absolute_integral_sum_mul_le hK hg (ha.trans hstart)
    horder.1.le horder.2 hTb z G hGc (fun _ => 1)
  simp only [abs_one, one_mul, abs_of_nonneg (hG0 _ _ _)] at hsum
  calc
    _ = ∫ t in s..d, ∫ x, |∑ a : Fin k × Fin k, G a t x| ∂ν t := by
      apply intervalIntegral.integral_congr
      intro t _
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← heq]
      exact (abs_of_nonneg (Finset.sum_nonneg (fun a _ => hG0 a t x))).symm
    _ ≤ ∑ a : Fin k × Fin k, ∫ t in s..d, ∫ x, G a t x ∂ν t := hsum
    _ ≤ ∑ _a : Fin k × Fin k, r ^ 2 * (Real.sqrt A * Real.sqrt B) :=
      Finset.sum_le_sum (fun a _ => hpair a.1 a.2)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      ring

end RicciFlow.Bamler.Structure
