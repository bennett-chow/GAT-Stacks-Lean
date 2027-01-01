/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.L1PoincareTime
import RicciFlow.Geometry.Operator.Hessian.NormContinuity
import RicciFlow.Geometry.Operator.Hessian.Kato
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel

/-! # Normalized gradient L1 control with the actual moving mean -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Sharp L1 Poincare and the intrinsic Kato estimate control normalized
scalar gradient energy by its actual Hessian energy and absolute moving mean.
The original closed band and all finite dimensions are retained. -/
theorem normalized_gradient_l1_le_energy_hessian_and_mean
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b s d T a₀ b₀ : ℝ}
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc s d ⊆ J.carrier) (hflow : Ioo s T ⊆ J.regular)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (p : M) :
    let g := S.base.metric
    let ν := fun t => conjugateKernelMeasure g K T p t
    let V := fun t x => normGradSqFun (g t) (u t) x / (4 * a₀)
    let Z := fun t x => V t x - 1
    let Hq := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x) / (4 * a₀)
    let A := fun F => ∫ t in s..d, ∫ x, F t x ∂ν t
    IntegrableOn (fun t => ∫ x, |Z t x| ∂ν t) (Icc s d) ∧
      A (fun t x => |Z t x|) ≤ b₀ * A V + (Real.pi * (T - s) / b₀) * A Hq +
        ∫ t in s..d, |∫ x, Z t x ∂ν t| := by
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T p t
  let V := fun t x => normGradSqFun (g t) (u t) x / (4 * a₀)
  let Z := fun t x => V t x - 1
  let Hq := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x) / (4 * a₀)
  let G := fun t x => Real.sqrt (normGradSqFun (g t) (Z t) x)
  let C := Real.pi * (T - s)
  change IntegrableOn (fun t => ∫ x, |Z t x| ∂ν t) (Icc s d) ∧ _
  rcases eq_or_lt_of_le hsd with hsd' | hsd'
  · subst d
    constructor
    · simpa only [Icc_self] using
        (integrableOn_singleton (f := fun t => ∫ x, |Z t x| ∂ν t)
          (μ := volume) (x := s) (hx := by simp))
    · simp
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hV : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry V)
      (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hm hu).div_const _
  have hZ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry Z)
      (Icc s d ×ˢ univ) := hV.sub contMDiffOn_const
  have hH : ContinuousOn (Function.uncurry Hq) (Icc s d ×ˢ univ) :=
    (hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc hsd') hm
      (hS.smoothMetric.metricTensor_cont.mono hcarrier) u hu).div_const _
  have hG : ContinuousOn (Function.uncurry G) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hm hZ).continuousOn.sqrt
  have hSR (t : ℝ) (ht : t ∈ Ioo s T) (x : M) (W : TangentSpace I x) :
      -2 * ricciTensor (g t) x W W ≤ deriv (fun q => (g q).inner x W W) t := by
    have hh := metricDerivAt S hS ⟨t, hflow ht⟩ x W W
    change HasDerivAt _ (-2 * metricRicciAt (g t) x (vec2 W W)) t at hh
    simpa only [SolutionOn.family_metric, metricRicciAt_apply_eq_ricciTensor] using hh.deriv.ge
  have hp := moving_l1_poincare_integrable_and_le hK hg has hsd hdT hTb Z hZ hSR p
  have hmov (F : ℝ → M → ℝ)
      (hc : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, F t x ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdT))
      hTb p htime F hc
  have hVi := (hmov V hV.continuousOn).intervalIntegrable_of_Icc (μ := volume) hsd
  have hHi := (hmov Hq hH).intervalIntegrable_of_Icc (μ := volume) hsd
  have hGi := (hmov G hG).intervalIntegrable_of_Icc (μ := volume) hsd
  have hpoint (t : ℝ) (ht : t ∈ Icc s d) (x : M) :
      Real.sqrt C * G t x ≤ b₀ * V t x + (C / b₀) * Hq t x := by
    have hus : ContMDiff I 𝓘(ℝ) ∞ (u t) := contMDiffOn_univ.mp
      (hu.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun z _ => ⟨ht, mem_univ z⟩))
    let Q := normGradSqFun (g t) (u t) x
    let H := normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x)
    have hQ : 0 ≤ Q := normGradSqFun_nonneg (g t) (u t) x
    have hHn : 0 ≤ H := normSq0S_nonneg (g t) x 2 _
    have hC : 0 ≤ C := mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (hsd.trans hdT.le))
    have hα : 0 < 4 * a₀ := by positivity
    have hd : HasDerivAt (fun z : ℝ => z / (4 * a₀) - 1) (1 / (4 * a₀)) Q :=
      ((hasDerivAt_id Q).div_const _).sub_const _
    have he : G t x = (1 / (4 * a₀)) *
        Real.sqrt (normGradSqFun (g t) (normGradSqFun (g t) (u t)) x) := by
      rw [show G t x = Real.sqrt (normGradSqFun (g t)
        (fun z => normGradSqFun (g t) (u t) z / (4 * a₀) - 1) x) from rfl,
        sqrt_normGradSqFun_comp (g t)
          ((normGradSqFun_contMDiff (g t) hus).mdifferentiable (by simp) x)
          hd.differentiableAt, hd.deriv, abs_of_nonneg (by positivity)]
    have hk := sqrt_normGradSq_normGradSq_le (g t) hus x
    have hy : 2 * Real.sqrt C * Real.sqrt H * Real.sqrt Q ≤ b₀ * Q + C / b₀ * H := by
      apply (mul_le_mul_iff_right₀ hb₀).mp
      have heq : b₀ * (b₀ * Q + C / b₀ * H) = b₀ ^ 2 * Q + C * H := by
        field_simp
      rw [heq]
      have hs := sq_nonneg (b₀ * Real.sqrt Q - Real.sqrt C * Real.sqrt H)
      nlinarith [Real.sq_sqrt hQ, Real.sq_sqrt hHn, Real.sq_sqrt hC]
    calc
      Real.sqrt C * G t x ≤ Real.sqrt C * ((1 / (4 * a₀)) *
          (2 * Real.sqrt H * Real.sqrt Q)) := by
        rw [he]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hk (by positivity)) (Real.sqrt_nonneg _)
      _ = (2 * Real.sqrt C * Real.sqrt H * Real.sqrt Q) / (4 * a₀) := by ring
      _ ≤ (b₀ * Q + C / b₀ * H) / (4 * a₀) := div_le_div_of_nonneg_right hy hα.le
      _ = b₀ * V t x + (C / b₀) * Hq t x := by dsimp only [V, Hq, Q, H]; ring
  have hspace (t : ℝ) (ht : t ∈ Icc s d) :
      Real.sqrt C * (∫ x, G t x ∂ν t) ≤
        b₀ * (∫ x, V t x ∂ν t) + (C / b₀) * (∫ x, Hq t x ∂ν t) := by
    let := hK.isProbabilityMeasure_conjugate (has.trans ht.1) (ht.2.trans hdT.le) hTb p
    have hi (F : ℝ → M → ℝ)
        (hc : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ)) : Integrable (F t) (ν t) :=
      (continuousOn_univ.mp (hc.uncurry_left t ht)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hb := integral_mono ((hi G hG).const_mul _) (((hi V hV.continuousOn).const_mul _).add
      ((hi Hq hH).const_mul _)) (hpoint t ht)
    simp only [Pi.add_apply] at hb
    rw [integral_add ((hi V hV.continuousOn).const_mul _) ((hi Hq hH).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul] at hb
    exact hb
  have hb := intervalIntegral.integral_mono_on (μ := volume) hsd (hGi.const_mul _)
    ((hVi.const_mul _).add (hHi.const_mul _)) hspace
  rw [intervalIntegral.integral_add (hVi.const_mul _) (hHi.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hb
  exact ⟨hp.1, hp.2.trans (add_le_add hb le_rfl)⟩

end RicciFlow.Analysis.Heat.Evolving
