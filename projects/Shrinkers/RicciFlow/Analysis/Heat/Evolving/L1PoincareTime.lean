/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.L1Poincare
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity

/-! # First-moment Poincare with the actual mean and time integration

The smooth all-dimension sharp inequality, including the absolute mean,
and its closed-band moving-measure consequence. The scalar field is never
extended outside its original time band.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Sharp smooth first-moment Poincare with the absolute value of the actual
mean. Signed functions and all dimensions are retained. -/
theorem integral_abs_conjugateKernel_le_gradient_add_abs_integral_of_smooth
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hSR : ∀ t ∈ Ioo s T, ∀ (x : M) (V : TangentSpace I x),
      -2 * ricciTensor (g t) x V V ≤ deriv (fun q => (g q).inner x V V) t)
    (p : M) :
    (∫ x, |u x| ∂conjugateKernelMeasure g K T p s) ≤
      Real.sqrt (Real.pi * (T - s)) *
        (∫ x, Real.sqrt (normGradSqFun (g s) u x) ∂conjugateKernelMeasure g K T p s) +
      |∫ x, u x ∂conjugateKernelMeasure g K T p s| := by
  let ν := conjugateKernelMeasure g K T p s
  let := hK.isProbabilityMeasure_conjugate has hsT.le hTb p
  have hi : Integrable u ν :=
    hu.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc : Integrable (fun x => |u x - ∫ z, u z ∂ν|) ν :=
    (hi.sub (integrable_const (∫ x, u x ∂ν))).abs
  have hb := integral_mono hi.abs (hc.add (integrable_const |∫ x, u x ∂ν|))
    (fun x => (show |u x| ≤ |u x - ∫ z, u z ∂ν| + |∫ z, u z ∂ν| from by
      calc
        _ = |(u x - ∫ z, u z ∂ν) + ∫ z, u z ∂ν| := by rw [sub_add_cancel]
        _ ≤ _ := abs_add_le _ _))
  simp only [Pi.add_apply] at hb
  rw [integral_add hc (integrable_const _)] at hb
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hb
  exact hb.trans (add_le_add
    (integral_abs_sub_integral_conjugateKernel_le_gradient_of_smooth
      hK hg has hsT hTb hu hSR p) le_rfl)

/-- The actual absolute time integral is bounded by the first gradient
moment and the absolute moving mean, on any closed band before the pole. -/
theorem moving_l1_poincare_integrable_and_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hSR : ∀ t ∈ Ioo s T, ∀ (x : M) (V : TangentSpace I x),
      -2 * ricciTensor (g t) x V V ≤ deriv (fun q => (g q).inner x V V) t)
    (p : M) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    let F := fun t => ∫ x, |u t x| ∂ν t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤
        Real.sqrt (Real.pi * (T - s)) *
          (∫ t in s..d, ∫ x, Real.sqrt (normGradSqFun (g t) (u t) x) ∂ν t) +
        ∫ t in s..d, |∫ x, u t x ∂ν t| := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  let G := fun t x => Real.sqrt (normGradSqFun (g t) (u t) x)
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hGc : ContinuousOn (Function.uncurry G) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g (u := u) hm hu).continuousOn.sqrt
  have hmov (f : ℝ → M → ℝ)
      (hc : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, f t x ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdT))
      hTb p htime f hc
  have hF := hmov (fun t x => |u t x|) hu.continuousOn.abs
  have hG := hmov G hGc
  have hM := (hmov u hu.continuousOn).abs
  have hp (t : ℝ) (ht : t ∈ Icc s d) : (∫ x, |u t x| ∂ν t) ≤
      Real.sqrt (Real.pi * (T - s)) * (∫ x, G t x ∂ν t) + |∫ x, u t x ∂ν t| := by
    have hus : ContMDiff I 𝓘(ℝ) ∞ (u t) := contMDiffOn_univ.mp
      (hu.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun x _ => ⟨ht, mem_univ x⟩))
    have hb := integral_abs_conjugateKernel_le_gradient_add_abs_integral_of_smooth hK hg
      (has.trans ht.1) (ht.2.trans_lt hdT) hTb hus
      (fun q hq => hSR q ⟨ht.1.trans_lt hq.1, hq.2⟩) p
    apply hb.trans
    apply add_le_add _ le_rfl
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 T) Real.pi_pos.le))
      (integral_nonneg (fun x => Real.sqrt_nonneg _))
  have hGi := hG.intervalIntegrable_of_Icc (μ := volume) hsd
  have hMi := hM.intervalIntegrable_of_Icc (μ := volume) hsd
  have hb := intervalIntegral.integral_mono_on (μ := volume) hsd
    (hF.intervalIntegrable_of_Icc hsd) ((hGi.const_mul _).add hMi) hp
  rw [intervalIntegral.integral_add (hGi.const_mul _) hMi,
    intervalIntegral.integral_const_mul] at hb
  exact ⟨hF.integrableOn_Icc, hb⟩

end RicciFlow.Analysis.Heat.Evolving
