/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCaloricHeightFourierResidual
import RicciFlow.Analysis.Heat.Evolving.MeanVariation
import RicciFlow.Geometry.Operator.Gradient.PairingRegularity

/-! # Fourier comparison against the actual closed conjugate measures -/
noncomputable section
open Set Function MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Parabolic RicciFlow.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The horizontal test and the caloric height evolve on the same closed flow.
Their mixed heat integrals differ at the two ends by at most the integrated
unit-gradient defect and signed cross-gradient error on that very pole family. -/
theorem closedLine_mixed_fourier_comparison_on_original_kernel
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d T : ℝ} (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b) (p : M)
    (u w : ℝ → M → ℝ) (B k θ : ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry u) (Icc s d ×ˢ univ))
    (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry w) (Icc s d ×ˢ univ))
    (heatU : ∀ t ∈ Ioo s d, ∀ x, HasDerivAt (fun r => u r x) (sliceLaplacian g t (u t) x) t)
    (heatW : ∀ t ∈ Ioo s d, ∀ x, HasDerivAt (fun r => w r x) (sliceLaplacian g t (w t) x) t)
    (cap : ∀ t ∈ Ioo s d, ∀ x, |u t x| ≤ B) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    let D (t : ℝ) (x : M) := (g t).inner x (gradientFun (g t) (w t) x) (gradientFun (g t) (w t) x)
    let P (t : ℝ) (x : M) := (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (w t) x)
    |(∫ x, u d x * closedLineHeatMode s k θ d (w d x) ∂ν d) -
      ∫ x, u s x * Real.cos (k * w s x - θ) ∂ν s| ≤
      ∫ t in s..d, ∫ x, B * k ^ 2 * |D t x - 1| + 2 * |k| * |P t x| ∂ν t := by
  intro ν D P
  rcases hsd.eq_or_lt with rfl | strict
  · simp [closedLineHeatMode_initial]
  let v t x := u t x * closedLineHeatMode s k θ t (w t x)
  have sv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry v) (Icc s d ×ˢ univ) :=
    hu.mul (((Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul
      (contMDiff_fst.sub contMDiff_const))).contMDiffOn).mul
      (Real.contDiff_cos.contMDiff.comp_contMDiffOn ((contMDiffOn_const.mul hw).sub
        contMDiffOn_const)))
  have initial (x : M) : v s x = u s x * Real.cos (k * w s x - θ) := by
    simp only [v,closedLineHeatMode_initial]
  have est := abs_conjugate_integral_sub_le_heat_residual hK hg has hdT hTb p v sv
    (right_mem_Icc.mpr hsd) (left_mem_Icc.mpr hsd)
  simp only [initial] at est
  apply est.trans
  let R (t : ℝ) (x : M) := derivWithin (fun r => v r x) (Icc s d) t - sliceLaplacian g t (v t) x
  let err (t : ℝ) (x : M) := B * k ^ 2 * |D t x - 1| + 2 * |k| * |P t x|
  have times : Icc s d ⊆ Icc a T := Icc_subset_Icc has hdT.le
  have metric := hg.contMDiffOn.mono
    (prod_mono (times.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have cD := (gradient_pairing_contMDiffOn_family g metric w w hw hw).continuousOn
  have cP := (gradient_pairing_contMDiffOn_family g metric u w hu hw).continuousOn
  have cE : ContinuousOn (uncurry err) (Icc s d ×ˢ univ) :=
    (continuousOn_const.mul (cD.sub continuousOn_const).abs).add (continuousOn_const.mul cP.abs)
  have cR : ContinuousOn (uncurry R) (Icc s d ×ˢ univ) :=
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc strict) metric sv).continuousOn
  have int {f : ℝ → M → ℝ} (cf : ContinuousOn (uncurry f) (Icc s d ×ˢ univ)) :
      IntervalIntegrable (fun t => ∫ x, f t x ∂ν t) volume s d :=
    (hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdT)) hTb p
      times f cf).intervalIntegrable_of_Icc hsd
  apply intervalIntegral.integral_mono_on_of_le_Ioo hsd (int (f := fun t x => |R t x|) cR.abs)
    (int cE)
  intro t ht
  have closed := Ioo_subset_Icc_self ht
  let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
    (times closed).1 (times closed).2 hTb p
  have spaceInt {f : ℝ → M → ℝ} (cf : ContinuousOn (uncurry f) (Icc s d ×ˢ univ)) :
      Integrable (f t) (ν t) := (cf.comp_continuous (continuous_const.prodMk continuous_id)
        (fun x => ⟨closed,mem_univ x⟩)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  apply integral_mono (spaceInt (f := fun t x => |R t x|) cR.abs) (spaceInt cE)
  intro x
  have slice {f : ℝ → M → ℝ} (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (uncurry f) (Icc s d ×ˢ univ)) : ContMDiff I 𝓘(ℝ) ∞ (f t) :=
    contMDiffOn_univ.mp (hf.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun z _ => ⟨closed,mem_univ z⟩))
  have residual := closedLine_mixed_mode_residual_of_caloric_height (g t) u w s k θ t x
    (slice hu) (slice hw) (heatU t ht x) (heatW t ht x)
  change deriv (fun r => v r x) t - sliceLaplacian g t (v t) x = _ at residual
  let A := Real.exp (-(k ^ 2) * (t - s))
  have hA : |A| ≤ 1 := (abs_of_pos (Real.exp_pos _)).le.trans
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (sub_nonneg.mpr ht.1.le)))
  change |derivWithin (fun r => v r x) (Icc s d) t - sliceLaplacian g t (v t) x| ≤ err t x
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),residual,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) hA).trans
  apply (abs_add_le ..).trans
  apply add_le_add
  · simp only [abs_mul,abs_of_nonneg (sq_nonneg k)]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (by positivity)
      (Real.abs_cos_le_one _)).trans (mul_le_mul_of_nonneg_right (cap t ht x) (sq_nonneg k)))
      (abs_nonneg _)
  · simp only [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (Real.abs_sin_le_one _)) (abs_nonneg _)

end RicciFlow.VolumeDichotomy
