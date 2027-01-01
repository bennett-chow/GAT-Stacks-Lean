/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.WeightedCutoffHeatBalance

/-! # Exact weighted mass of an actual ordinary heat charge

This is the algebraic source-plus-adjoint identity for C H − □U on one
fixed closed band. In the original slicing application H is the sum of
original Hessian squares, or zero for the first prefix.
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

/-- The exact ordinary-charge integral on the original band. Smoothness
of U and continuity of H produce all integrability; neither a charge
budget nor a heat-residual bound is an assumption. -/
theorem integral_cutoff_heat_charge_eq_source_add_adjoint_pairing
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (has : a ≤ s) (hsd : s < d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (α C : ℝ) (U H : ℝ → M → ℝ)
    (hU : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry U) (Icc s d ×ˢ univ))
    (hH : ContinuousOn (Function.uncurry H) (Icc s d ×ˢ univ))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχs : χ s = 0) (hχd : χ d = 0) :
    let g := S.base.metric
    let f := fun t => kernelPotential g K t T p
    let ν := fun t => conjugateKernelMeasure g K T p t
    let R := fun t x => derivWithin (fun r => U r x) (Icc s d) t -
      sliceLaplacian g t (U t) x
    let B := fun t x => deriv χ t + χ t *
      (α * ((Module.finrank ℝ E : ℝ) / (2 * (T - t)) - metricScalarAt (g t) x) +
        (α ^ 2 - α) * normGradSqFun (g t) (f t) x)
    IntervalIntegrable (fun t => ∫ x, χ t * (C * H t x - R t x) *
      Real.exp (α * f t x) ∂ν t) volume s d ∧
      (∫ t in s..d, ∫ x, χ t * (C * H t x - R t x) *
        Real.exp (α * f t x) ∂ν t) =
      C * (∫ t in s..d, ∫ x, χ t * H t x * Real.exp (α * f t x) ∂ν t) +
        ∫ t in s..d, ∫ x, (U t x - 1) * B t x * Real.exp (α * f t x) ∂ν t := by
  let g := S.base.metric
  let f := fun t => kernelPotential g K t T p
  let ν := fun t => conjugateKernelMeasure g K T p t
  let R := fun t x => derivWithin (fun r => U r x) (Icc s d) t -
    sliceLaplacian g t (U t) x
  let W := fun t x => Real.exp (α * f t x)
  let F := fun t x => χ t * H t x * W t x
  let L := fun t x => χ t * R t x * W t x
  let Q := fun t x => χ t * (C * H t x - R t x) * W t x
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hbefore : Icc s d ⊆ Ico a T := fun t ht => ⟨has.trans ht.1, ht.2.trans_lt hdT⟩
  have haT : a < T := has.trans_lt (hsd.trans hdT)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hRc : ContinuousOn (Function.uncurry R) (Icc s d ×ˢ univ) :=
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd) hmetric hU).continuousOn
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).continuousOn.mono
    (prod_mono hbefore Subset.rfl)
  have hWc : ContinuousOn (Function.uncurry W) (Icc s d ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (hf.const_mul α)
  have hχc : ContinuousOn (fun z : ℝ × M => χ z.1) (Icc s d ×ˢ univ) :=
    (hχ.continuous.comp continuous_fst).continuousOn
  have hFc : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ) :=
    ((hχc.mul hH).mul hWc).congr (fun _ _ => rfl)
  have hLc : ContinuousOn (Function.uncurry L) (Icc s d ×ˢ univ) :=
    ((hχc.mul hRc).mul hWc).congr (fun _ _ => rfl)
  have hFmean := hK.continuousOn_conjugate_moving_integral hg haT hTb p htime F hFc
  have hFi : IntervalIntegrable (fun t => ∫ x, F t x ∂ν t) volume s d :=
    hFmean.intervalIntegrable_of_Icc hsd.le
  have hbalance := integral_cutoff_heat_residual_eq_neg_adjoint_pairing S hS hflow hg hK
    has hsd hdT hTb p α U hU χ hχ hχs hχd
  have hLi : IntervalIntegrable (fun t => ∫ x, L t x ∂ν t) volume s d := hbalance.1
  have hsplit (t : ℝ) (ht : t ∈ Icc s d) :
      (∫ x, Q t x ∂ν t) = C * (∫ x, F t x ∂ν t) - ∫ x, L t x ∂ν t := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hTb p
    have hiF := (continuousOn_univ.mp (hFc.uncurry_left t ht)).integrable_of_hasCompactSupport
      (μ := ν t) (HasCompactSupport.of_compactSpace _)
    have hiL := (continuousOn_univ.mp (hLc.uncurry_left t ht)).integrable_of_hasCompactSupport
      (μ := ν t) (HasCompactSupport.of_compactSpace _)
    rw [← integral_const_mul, ← integral_sub (hiF.const_mul C) hiL]
    apply integral_congr_ae
    filter_upwards [] with x
    dsimp only [Q, F, L]
    ring
  have hQi : IntervalIntegrable (fun t => ∫ x, Q t x ∂ν t) volume s d := by
    apply ((hFi.const_mul C).sub hLi).congr_ae
    change ∀ᵐ t ∂volume.restrict (uIoc s d),
      C * (∫ x, F t x ∂ν t) - (∫ x, L t x ∂ν t) = ∫ x, Q t x ∂ν t
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [] with t
    intro ht
    exact (hsplit t (by simpa only [uIcc_of_le hsd.le] using uIoc_subset_uIcc ht)).symm
  refine ⟨hQi, ?_⟩
  change (∫ t in s..d, ∫ x, Q t x ∂ν t) = _
  calc
    _ = ∫ t in s..d, C * (∫ x, F t x ∂ν t) - ∫ x, L t x ∂ν t := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact hsplit t (by simpa only [uIcc_of_le hsd.le] using ht)
    _ = C * (∫ t in s..d, ∫ x, F t x ∂ν t) - ∫ t in s..d, ∫ x, L t x ∂ν t := by
      rw [intervalIntegral.integral_sub (hFi.const_mul C) hLi,
        intervalIntegral.integral_const_mul]
    _ = _ := by rw [hbalance.2.2]; ring
end RicciFlow.Bamler.Entropy
