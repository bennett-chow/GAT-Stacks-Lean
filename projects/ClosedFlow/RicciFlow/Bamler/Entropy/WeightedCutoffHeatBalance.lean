/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.WeightedSignedHeatBalance

/-! # Signed cutoff pairing of an actual heat residual

This is an exact integration identity, not a heat-defect estimate. In its
Jacobian application the smooth test is the positive regularization of the
actual ordered two-form; the signed pairing prevents losing its negative
heat residual at critical points.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The cutoff-weighted actual heat residual is exactly the signed adjoint
pairing with `U-1`. The cutoff vanishes on the original two faces, and all
integrability is produced by the actual compact smooth data. -/
theorem integral_cutoff_heat_residual_eq_neg_adjoint_pairing
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (has : a ≤ s) (hsd : s < d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (α : ℝ) (U : ℝ → M → ℝ)
    (hU : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry U) (Icc s d ×ˢ univ))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχs : χ s = 0) (hχd : χ d = 0) :
    let g := S.base.metric
    let f := fun t => kernelPotential g K t T p
    let ν := fun t => conjugateKernelMeasure g K T p t
    let R := fun t x => derivWithin (fun r => U r x) (Icc s d) t -
      sliceLaplacian g t (U t) x
    let B := fun t x => deriv χ t + χ t *
      (α * ((Module.finrank ℝ E : ℝ) / (2 * (T - t)) - metricScalarAt (g t) x) +
        (α ^ 2 - α) * normGradSqFun (g t) (f t) x)
    IntervalIntegrable (fun t => ∫ x, χ t * R t x * Real.exp (α * f t x) ∂ν t)
        volume s d ∧
      IntervalIntegrable (fun t => ∫ x, (U t x - 1) * B t x *
        Real.exp (α * f t x) ∂ν t) volume s d ∧
      (∫ t in s..d, ∫ x, χ t * R t x * Real.exp (α * f t x) ∂ν t) =
        -(∫ t in s..d, ∫ x, (U t x - 1) * B t x * Real.exp (α * f t x) ∂ν t) := by
  let g := S.base.metric
  let f := fun t => kernelPotential g K t T p
  let ν := fun t => conjugateKernelMeasure g K T p t
  let R := fun t x => derivWithin (fun r => U r x) (Icc s d) t -
    sliceLaplacian g t (U t) x
  let B := fun t x => deriv χ t + χ t *
    (α * ((Module.finrank ℝ E : ℝ) / (2 * (T - t)) - metricScalarAt (g t) x) +
      (α ^ 2 - α) * normGradSqFun (g t) (f t) x)
  let L := fun t x => χ t * R t x * Real.exp (α * f t x)
  let D := fun t x => (U t x - 1) * B t x * Real.exp (α * f t x)
  let ψ := fun t x => χ t * (U t x - 1)
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hbefore : Icc s d ⊆ Ico a T := fun t ht => ⟨has.trans ht.1, ht.2.trans_lt hdT⟩
  have haT : a < T := has.trans_lt (hsd.trans hdT)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (prod_mono hbefore Subset.rfl)
  have hRc : ContinuousOn (Function.uncurry R) (Icc s d ×ˢ univ) :=
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd) hmetric hU).continuousOn
  have hχsm : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × M => χ z.1) (Icc s d ×ˢ univ) :=
    hχ.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hψ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry ψ) (Icc s d ×ˢ univ) :=
    hχsm.mul (hU.sub contMDiffOn_const)
  have hsc := (contMDiffOn_scalar_of_joint_metric_normed g hmetric).continuousOn
  have hqc : ContinuousOn
      (fun z : ℝ × M => normGradSqFun (g z.1) (f z.1) z.2) (Icc s d ×ˢ univ) := by
    simpa only [normGradSqFun, gradient_eq_gradFun] using
      (contMDiffOn_gradient_energy_of_joint_metric_within_normed g (u := f) hmetric hf).continuousOn
  have hτ : ContinuousOn (fun z : ℝ × M => T - z.1) (Icc s d ×ˢ univ) :=
    continuousOn_const.sub continuousOn_fst
  have hτne : ∀ z ∈ Icc s d ×ˢ (univ : Set M), 2 * (T - z.1) ≠ 0 := by
    intro z hz
    exact mul_ne_zero (by norm_num) (sub_pos.mpr (hz.1.2.trans_lt hdT)).ne'
  have hfrac : ContinuousOn
      (fun z : ℝ × M => (Module.finrank ℝ E : ℝ) / (2 * (T - z.1)))
      (Icc s d ×ˢ univ) := continuousOn_const.div (continuousOn_const.mul hτ) hτne
  have hχdc : ContinuousOn (fun z : ℝ × M => deriv χ z.1) (Icc s d ×ˢ univ) :=
    ((hχ.continuous_deriv (by simp)).comp continuous_fst).continuousOn
  have hBc : ContinuousOn (Function.uncurry B) (Icc s d ×ˢ univ) :=
    hχdc.add (hχsm.continuousOn.mul
      (((hfrac.sub hsc).const_mul α).add (hqc.const_mul (α ^ 2 - α))))
  have he : ContinuousOn
      (fun z : ℝ × M => Real.exp (α * f z.1 z.2)) (Icc s d ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (hf.continuousOn.const_mul α)
  have hLc : ContinuousOn (Function.uncurry L) (Icc s d ×ˢ univ) :=
    (hχsm.continuousOn.mul hRc).mul he
  have hDc : ContinuousOn (Function.uncurry D) (Icc s d ×ˢ univ) :=
    (((hU.continuousOn.sub continuousOn_const).mul hBc).mul he)
  have hLmean := hK.continuousOn_conjugate_moving_integral hg haT hTb p htime L hLc
  have hDmean := hK.continuousOn_conjugate_moving_integral hg haT hTb p htime D hDc
  have hLi : IntervalIntegrable (fun t => ∫ x, L t x ∂ν t) volume s d :=
    hLmean.intervalIntegrable_of_Icc hsd.le
  have hDi : IntervalIntegrable (fun t => ∫ x, D t x ∂ν t) volume s d :=
    hDmean.intervalIntegrable_of_Icc hsd.le
  have hdensity (t : ℝ) (ht : t ∈ Icc s d) (x : M) :
      (derivWithin (fun r => ψ r x) (Icc s d) t - sliceLaplacian g t (ψ t) x +
        α * ψ t x * ((Module.finrank ℝ E : ℝ) / (2 * (T - t)) - metricScalarAt (g t) x) +
        (α ^ 2 - α) * ψ t x * normGradSqFun (g t) (f t) x) *
          Real.exp (α * f t x) = L t x + D t x := by
    have hUt : ContDiffOn ℝ ∞ (fun r => U r x) (Icc s d) :=
      (hU.comp (contMDiffOn_id.prodMk contMDiffOn_const)
        (fun r hr => ⟨hr, mem_univ x⟩)).contDiffOn
    have hUd := ((hUt.differentiableOn (by simp)) t ht).hasDerivWithinAt
    have hχdt : HasDerivWithinAt χ (deriv χ t) (Icc s d) t :=
      ((hχ.differentiable (by simp)) t).hasDerivAt.hasDerivWithinAt
    have hd := (hχdt.mul (hUd.sub_const 1)).derivWithin (uniqueDiffOn_Icc hsd t ht)
    have hUs : ContMDiff I 𝓘(ℝ) ∞ (U t) := by
      rw [← contMDiffOn_univ]
      exact hU.comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun z _ => ⟨ht, mem_univ z⟩)
    have hsub := hUs.sub (contMDiff_const (c := (1 : ℝ)))
    have hlap := laplacian_const_smul (LeviCivita (g t)) (g t) (χ t) (x := x)
      (hsub.mdifferentiable (by simp))
      ((gradFun_contMDiff_total (g t) hsub).mdifferentiableAt (by simp))
    change sliceLaplacian g t (ψ t) x = χ t *
      laplacian (LeviCivita (g t)) (g t) (fun z => U t z - 1) x at hlap
    rw [laplacian_sub_const (LeviCivita (g t)) (g t) 1
      (hUs.mdifferentiable (by simp)) x] at hlap
    change derivWithin (fun r => ψ r x) (Icc s d) t = _ at hd
    dsimp only [L, D, R, B]
    rw [hd, hlap]
    dsimp only [ψ, sliceLaplacian]
    ring
  have hbal := integral_exp_kernelPotential_heat_balance S hS hflow hg hK
    has hsd hdT hTb p α ψ hψ
  have hsplit :
      (∫ t in s..d, ∫ x,
        (derivWithin (fun r => ψ r x) (Icc s d) t - sliceLaplacian g t (ψ t) x +
          α * ψ t x * ((Module.finrank ℝ E : ℝ) / (2 * (T - t)) -
            metricScalarAt (g t) x) +
          (α ^ 2 - α) * ψ t x * normGradSqFun (g t) (f t) x) *
            Real.exp (α * f t x) ∂ν t) =
        (∫ t in s..d, ∫ x, L t x ∂ν t) + (∫ t in s..d, ∫ x, D t x ∂ν t) := by
    rw [← intervalIntegral.integral_add hLi hDi]
    apply intervalIntegral.integral_congr
    intro t ht
    have htt : t ∈ Icc s d := by simpa only [uIcc_of_le hsd.le] using ht
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime htt).1 (htime htt).2 hTb p
    have hLit : Integrable (L t) (ν t) :=
      (continuousOn_univ.mp (hLc.uncurry_left t htt)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hDit : Integrable (D t) (ν t) :=
      (continuousOn_univ.mp (hDc.uncurry_left t htt)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change _ = (∫ x, L t x ∂ν t) + (∫ x, D t x ∂ν t)
    rw [← integral_add hLit hDit]
    exact integral_congr_ae (Filter.Eventually.of_forall (hdensity t htt))
  have hzero :
      (∫ t in s..d, ∫ x, L t x ∂ν t) + (∫ t in s..d, ∫ x, D t x ∂ν t) = 0 := by
    rw [← hsplit]
    simpa only [ψ, hχs, hχd, zero_mul, integral_zero, sub_self] using hbal.2
  exact ⟨hLi, hDi, eq_neg_of_add_eq_zero_left hzero⟩

end RicciFlow.Bamler.Entropy
