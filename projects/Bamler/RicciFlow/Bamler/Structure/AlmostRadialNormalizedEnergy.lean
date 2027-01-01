/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialFullHessianEnergy
import RicciFlow.Bamler.Structure.AlmostRadialHeatResidual
import RicciFlow.Analysis.Heat.Evolving.NormalizedGradientMean
import RicciFlow.Analysis.Heat.Evolving.NormalizedGradientPoincare

/-! # Normalized radial gradient energy from the actual splitting errors

The analytic assembly in Bamler III eq_nabq_4a_abs_value. The normalizing
constant is the actual positive mean of the prescribed radial function.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual normalized radial gradient error is bounded by the actual
Hessian splitting, Gram, gradient and time errors. No free error budgets or
integrability data are supplied; the normalization is the actual anchor mean. -/
theorem almostRadial_normalized_gradient_l1_le_splitting_errors
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T U s d w r b₀ : ℝ} {p z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (has : a ≤ s) (hdT : d < T) (hdU : d < U) (hTb : T ≤ b) (hUb : U ≤ b)
    (hcarrier : Icc s d ⊆ J.carrier) (hflow : Ioo s U ⊆ J.regular)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y i)) (Icc s d ×ˢ univ))
    (hw : w ∈ Icc s d) (hb₀ : 0 < b₀)
    (hmean : 0 < ∫ x, almostRadialPotential S.base.metric K T r p y w x
      ∂conjugateKernelMeasure S.base.metric K U z w) :
    let g := S.base.metric
    let q := almostRadialPotential g K T r p y
    let ν := fun t => conjugateKernelMeasure g K U z t
    let a₀ := ∫ x, q w x ∂ν w
    let Hq := fun t x => normSq0S (g t) x 2
      (hessTensorAt (g t) (q t) x - (2 : ℝ) • (metricTensor0S (g t) x - ∑ j : Fin k,
        (differential1FormFun (I := I) (y j t) x).product
          (differential1FormFun (I := I) (y j t) x)))
    let G := fun t x => ∑ i : Fin k, ∑ j : Fin k,
      |(g t).inner x (gradientFun (g t) (y i t) x)
        (gradientFun (g t) (y j t) x) - (if i = j then 1 else 0)| ^ 2
    let D := fun t x => |deriv (fun v => q v x) t|
    let Eq := fun t x => |normGradSqFun (g t) (q t) x - 4 * q t x|
    let Z := fun t x => normGradSqFun (g t) (q t) x / (4 * a₀) - 1
    let A := fun F => ∫ t in s..d, ∫ x, F t x ∂ν t
    let c := 2 * ((Module.finrank ℝ E : ℝ) - (k : ℝ))
    let R := A D + Real.sqrt (Module.finrank ℝ E : ℝ) * Real.sqrt (d - s) *
      Real.sqrt (A Hq) + 2 * Real.sqrt (k : ℝ) * Real.sqrt (d - s) * Real.sqrt (A G)
    IntegrableOn (fun t => ∫ x, |Z t x| ∂ν t) (Icc s d) ∧
      A (fun t x => |Z t x|) ≤ b₀ * (d - s) +
        (b₀ + 1) * (A Eq / (4 * a₀) + (d - s) / a₀ * (|c| * (d - s) + R)) +
        (Real.pi * (U - s) / b₀) *
          ((2 * A Hq + 32 * (k : ℝ) * A G +
            (16 * (Module.finrank ℝ E : ℝ) + 32 * (k : ℝ) ^ 2) * (d - s)) / (4 * a₀)) := by
  let g := S.base.metric
  let q := almostRadialPotential g K T r p y
  let ν := fun t => conjugateKernelMeasure g K U z t
  let a₀ := ∫ x, q w x ∂ν w
  let V := fun t x => normGradSqFun (g t) (q t) x / (4 * a₀)
  let Z := fun t x => V t x - 1
  let MM := ∫ t in s..d, |∫ x, Z t x ∂ν t|
  let A := fun (F : ℝ → M → ℝ) => ∫ t in s..d, ∫ x, F t x ∂ν t
  have ha₀ : 0 < a₀ := hmean
  have hsd : s ≤ d := hw.1.trans hw.2
  have hbefore : Icc s d ⊆ Ico a T := fun t ht => ⟨has.trans ht.1, ht.2.trans_lt hdT⟩
  have hq := almostRadialPotential_contMDiffOn hK hTb hbefore hy r p
  have hp := normalized_gradient_l1_le_energy_hessian_and_mean hS hK hg has hsd hdU hUb
    hcarrier hflow q hq ha₀ hb₀ z
  have hm := normalized_gradient_mean_integrable_and_le hK hg has hdU hUb z q hq hw ha₀
    (c := 2 * ((Module.finrank ℝ E : ℝ) - (k : ℝ)))
  have hres := (almostRadialPotential_heat_residual_le_splitting_errors
    (r := r) (p := p) (z := z) hS hK hg has hsd hdT hdU hTb hUb hcarrier hy).2
  have hhess := (almostRadialPotential_hessian_energy_le_splitting_errors
    (r := r) (p := p) (z := z) hS hK hg has hsd hdT hdU hTb hUb hcarrier hy).2
  have htime : Icc s d ⊆ Icc a U := fun t ht => ⟨has.trans ht.1, ht.2.trans hdU.le⟩
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hUb)) Subset.rfl)
  have hVc : ContinuousOn (Function.uncurry V) (Icc s d ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric hq).continuousOn.div_const
      _
  have hZc : ContinuousOn (Function.uncurry Z) (Icc s d ×ˢ univ) := hVc.sub continuousOn_const
  have hmov (F : ℝ → M → ℝ)
      (hc : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, F t x ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdU))
      hUb z htime F hc
  have hVi := (hmov V hVc).intervalIntegrable_of_Icc (μ := volume) hsd
  have hMi := ((hmov Z hZc).abs).intervalIntegrable_of_Icc (μ := volume) hsd
  have hVmean (t : ℝ) (ht : t ∈ Icc s d) : (∫ x, V t x ∂ν t) ≤ 1 + |∫ x, Z t x ∂ν t| := by
    let := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 hUb z
    have hi : Integrable (V t) (ν t) :=
      (continuousOn_univ.mp (hVc.uncurry_left t ht)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have he : (∫ x, Z t x ∂ν t) = (∫ x, V t x ∂ν t) - 1 := by
      change (∫ x, V t x - 1 ∂ν t) = _
      rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
    have hh := le_abs_self (∫ x, Z t x ∂ν t)
    rw [he] at hh ⊢
    linarith only [hh]
  have hVbound : A V ≤ (d - s) + MM := by
    have hi : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume s d := intervalIntegrable_const
    have hh := intervalIntegral.integral_mono_on hsd hVi (hi.add hMi) hVmean
    rw [intervalIntegral.integral_add hi hMi, intervalIntegral.integral_const,
      smul_eq_mul, mul_one] at hh
    exact hh
  have hMbound := hm.2.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hres) (div_nonneg (sub_nonneg.mpr hsd) ha₀.le)))
  have hHbound := div_le_div_of_nonneg_right hhess (by positivity : 0 ≤ 4 * a₀)
  have hHidentity : A (fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (q t) x) / (4 * a₀)) =
      A (fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (q t) x)) / (4 * a₀) := by
    simp only [A, integral_div, intervalIntegral.integral_div]
  have hC : 0 ≤ Real.pi * (U - s) / b₀ :=
    div_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (hsd.trans hdU.le))) hb₀.le
  refine ⟨hp.1, ?_⟩
  have hstep := hp.2.trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hVbound hb₀.le)
      (mul_le_mul_of_nonneg_left (hHidentity.trans_le hHbound) hC)) le_rfl)
  have hMscale := mul_le_mul_of_nonneg_left hMbound (show 0 ≤ b₀ + 1 by positivity)
  dsimp only [A, V, Z, MM] at hstep hMscale ⊢
  linarith only [hstep, hMscale]

end RicciFlow.Bamler.Structure
