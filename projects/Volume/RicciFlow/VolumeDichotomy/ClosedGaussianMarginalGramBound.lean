/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMixedGaussianAtPole

/-! # The characteristic function of the actual closed height marginal -/
noncomputable section
open Set Function MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Parabolic RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
private theorem ofReal_closed_conjugate_time_integral
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s T : ℝ} (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b) (p : M) (D : ℝ → M → ℝ)
    (cont : ContinuousOn (uncurry D) (Icc s T ×ˢ univ)) (pos : ∀ t x, 0 ≤ D t x) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    ENNReal.ofReal (∫ t in s..T, ∫ x, D t x ∂ν t) =
      ∫⁻ t in Icc s T, ∫⁻ x, ENNReal.ofReal (D t x) ∂ν t := by
  intro ν
  have times : Icc s T ⊆ Icc a T := Icc_subset_Icc has le_rfl
  have avg := hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hsT) hTb p times D cont
  have hi : IntegrableOn (fun t => ∫ x, D t x ∂ν t) (Icc s T) volume :=
    avg.integrableOn_compact isCompact_Icc
  rw [intervalIntegral.integral_of_le hsT.le, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun t => integral_nonneg (pos t))]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
    (has.trans ht.1) ht.2 hTb p
  have hs : Continuous (D t) := continuousOn_univ.mp
    (cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x _ => ⟨ht,mem_univ x⟩)
  exact ofReal_integral_eq_lintegral_ofReal
    (hs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (.of_forall (pos t))

/-- For the height marginal the error in each translated cosine is controlled
solely by the integrated unit-gradient defect at the same pole. -/
theorem closedLine_gaussian_marginal_gram_bound
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s T : ℝ} (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b) (p : M)
    (w : ℝ → M → ℝ) (k θ : ℝ)
    (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry w) (Icc s T ×ˢ univ))
    (heat : ∀ t ∈ Ioo s T, ∀ x, HasDerivAt (fun r => w r x) (sliceLaplacian g t (w t) x) t) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    let H (t : ℝ) (x : M) := |normGradSqFun (g t) (w t) x - 1|
    ENNReal.ofReal |(∫ z, Real.cos (k*z-θ) ∂ProbabilityTheory.gaussianReal (w T p)
      (2 * Real.toNNReal (T-s))) - ∫ x, Real.cos (k*w s x-θ) ∂ν s| ≤
      ENNReal.ofReal (k^2) * ∫⁻ t in Icc s T, ∫⁻ x, ENNReal.ofReal (H t x) ∂ν t := by
  intro ν H
  have bound := closedLine_mixed_gaussian_comparison_at_terminal_pole hK hg has hsT hTb p
    (fun _ _ => 1) w 1 k θ contMDiffOn_const hw (fun t _ x =>
      (hasDerivAt_const t (1 : ℝ)).congr_deriv (laplacian_const _ _ 1 x).symm) heat
    (fun _ _ _ => le_of_eq (abs_of_pos zero_lt_one))
  simp only [one_mul,gradientFun_const,map_zero,zero_apply,abs_zero,
    mul_zero,add_zero,integral_const_mul,intervalIntegral.integral_const_mul] at bound
  have metric := hg.contMDiffOn.mono (prod_mono (Icc_subset_Icc has hTb) Subset.rfl)
  have cont : ContinuousOn (uncurry H) (Icc s T ×ˢ univ) :=
    ((gradient_pairing_contMDiffOn_family g metric w w hw hw).continuousOn.sub
      continuousOn_const).abs
  have eqn := ofReal_closed_conjugate_time_integral hK hg has hsT hTb p H cont
    (fun _ _ => abs_nonneg _)
  apply (ENNReal.ofReal_le_ofReal bound).trans_eq
  exact (ENNReal.ofReal_mul (sq_nonneg k)).trans (congrArg (ENNReal.ofReal (k^2) * ·) eqn)

end RicciFlow.VolumeDichotomy
