/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ContinuousReversePoincare
import RicciFlow.Analysis.Heat.Evolving.LogSobolevDeficits
/-!
# ContinuousReverseLogSobolev

Exact signed information deficit for continuous nonnegative initial data.
The signed identity, endpoint laws and constant equality classification retain
the same explicit canonical kernel. Initial zeros and identically zero data are
allowed. Kernel existence remains separate.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Positive-time information density is spatially continuous for C0 nonnegative
nonzero initial data, even when the initial datum has zeros. -/
theorem heatInformationDissipation_slice_continuous_weak
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (htb : t ≤ b) (hr : r ∈ Ioo s t)
    (φ : M → ℝ) (hφ : Continuous φ) (hφ₀ : ∀ y, 0 ≤ φ y) (hne : φ ≠ 0) :
    Continuous (heatInformationDissipation g s t (kernelEvolution g K s φ) r) := by
  have hst : s < t := hr.1.trans hr.2
  let u := kernelEvolution g K s φ r
  have hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u := by
    apply contMDiffOn_univ.mp
    exact (hK.smoothPositiveTimeData s ⟨has,hst.trans_le htb⟩ φ hφ).curry_right.mono
      (fun y _ => ⟨⟨hr.1,hr.2.le.trans htb⟩,mem_univ y⟩)
  have hp (y : M) : 0 < u y :=
    hK.kernelEvolution_pos has hr.1 (hr.2.le.trans htb) φ hφ hφ₀ hne y
  have hl : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => Real.log (u y)) :=
    contMDiffOn_univ.mp (hu.contMDiffOn.log (fun y _ => (hp y).ne'))
  exact hu.continuous.mul (heatBochnerDissipation_slice_continuous hg has hst htb
    ⟨hr.1.le,hr.2.le⟩ _ hl)

/-- The actual signed logarithmic dissipation is bounded below by -C times
information, without assuming an initial gradient or positive minimum. -/
theorem kernelInformationDissipation_lower_of_metricDefect_bound_weak
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r C : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (htb : t ≤ b) (hr : r ∈ Ioo s t)
    (φ : M → ℝ) (hφ : Continuous φ) (hφ₀ : ∀ y, 0 ≤ φ y) (hne : φ ≠ 0) (x : M)
    (hB : ∀ (y : M) (V : TangentSpace I y),
      -C * (g r).inner y V V ≤ deriv (fun q => (g q).inner y V V) r +
        2 * ricciTensor (g r) y V V) :
    -C * kernelHeatInformation g K s t φ x r ≤
      kernelInformationDissipation g K s t φ x r := by
  have hst : s < t := hr.1.trans hr.2
  let u := kernelEvolution g K s φ r
  have hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u := by
    apply contMDiffOn_univ.mp
    exact (hK.smoothPositiveTimeData s ⟨has,hst.trans_le htb⟩ φ hφ).curry_right.mono
      (fun y _ => ⟨⟨hr.1,hr.2.le.trans htb⟩,mem_univ y⟩)
  have hp (y : M) : 0 < u y :=
    hK.kernelEvolution_pos has hr.1 (hr.2.le.trans htb) φ hφ hφ₀ hne y
  have hcH := heatInformationDissipation_slice_continuous_weak hK hg has htb hr φ hφ hφ₀ hne
  have hcJ : Continuous (fun y => (g r).inner y (gradientFun (g r) u y)
      (gradientFun (g r) u y) / u y) := by
    have hh := hK.kernelEvolution_gradient_energy_continuousOn hg
      ⟨has,hst.trans_le htb⟩ φ hφ
    have hG := continuousOn_univ.mp (hh.comp (f := fun y : M => (r,y)) (s := univ)
      (continuous_const.prodMk continuous_id).continuousOn
      (fun y _ => ⟨⟨hr.1,hr.2.le.trans htb⟩,mem_univ y⟩))
    exact hG.div hu.continuous (fun y => (hp y).ne')
  let := hK.isProbabilityMeasure_conjugate (has.trans hr.1.le) hr.2.le htb x
  have hiH := hcH.integrable_of_hasCompactSupport
    (μ := conjugateKernelMeasure g K t x r) (HasCompactSupport.of_compactSpace _)
  have hiJ := hcJ.integrable_of_hasCompactSupport
    (μ := conjugateKernelMeasure g K t x r) (HasCompactSupport.of_compactSpace _)
  rw [kernelHeatInformation,kernelInformationDissipation,
    hK.kernelEvolution_eq_integral (has.trans hr.1.le) hr.2.le htb,
    hK.kernelEvolution_eq_integral (has.trans hr.1.le) hr.2.le htb,
    ← integral_const_mul]
  apply integral_mono (hiJ.const_mul (-C)) hiH
  intro y
  change -C * ((g r).inner y (gradientFun (g r) u y) (gradientFun (g r) u y) / u y) ≤
    u y * heatBochnerDissipation g s t (fun _ z => Real.log (u z)) r y
  rw [norm_gradient_sq_div_eq_mul_log (g r) (hu.mdifferentiable (by simp) y) (hp y).ne']
  have hh : -C * (g r).inner y (gradientFun (g r) (fun z => Real.log (u z)) y)
      (gradientFun (g r) (fun z => Real.log (u z)) y) ≤
      heatBochnerDissipation g s t (fun _ z => Real.log (u z)) r y := by
    unfold heatBochnerDissipation
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
    linarith [hB y (gradientFun (g r) (fun z => Real.log (u z)) y),
      normSq0S_nonneg (g r) y 2 (hessTensorAt (g r) (fun z => Real.log (u z)) y)]
  nlinarith [mul_le_mul_of_nonneg_left hh (hp y).le]
/-- Exact signed continuous-data information deficit, including zero data.
The equality classification below uses the same actual kernel and dissipation. -/
theorem conjugateKernel_continuous_reverse_logSobolev_identity
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) (hφ₀ : ∀ y, 0 ≤ φ y) (x : M) :
    Tendsto (fun r => (r-s)*kernelHeatInformation g K s t φ x r) (𝓝[>] s) (𝓝 0) ∧
    IntervalIntegrable (fun r => (r-s)*kernelInformationDissipation g K s t φ x r) volume s t ∧
    (∫ y, φ y * Real.log (φ y) ∂conjugateKernelMeasure g K t x s) -
      (∫ y, φ y ∂conjugateKernelMeasure g K t x s) *
        Real.log (∫ y, φ y ∂conjugateKernelMeasure g K t x s) -
      (t-s)*((g t).inner x (gradientFun (g t) (kernelEvolution g K s φ t) x)
        (gradientFun (g t) (kernelEvolution g K s φ t) x) / kernelEvolution g K s φ t x) =
      ∫ r in s..t, (r-s)*kernelInformationDissipation g K s t φ x r := by
  by_cases hz : φ = 0
  · subst φ
    have hH (r : ℝ) : kernelInformationDissipation g K s t 0 x r = 0 := by
      simp [kernelInformationDissipation,heatInformationDissipation,kernelEvolution]
    simp only [kernelHeatInformation_zero,hH,mul_zero]
    refine ⟨tendsto_const_nhds,intervalIntegrable_const,?_⟩
    simp [kernelEvolution]
  obtain ⟨C,hC,hB⟩ := hg.exists_metricDefect_bound ((has.trans_lt hst).trans_le htb)
  have hlow (r : ℝ) (hr : r ∈ Ioo s t) :
      -C * kernelHeatInformation g K s t φ x r ≤ kernelInformationDissipation g K s t φ x r := by
    apply kernelInformationDissipation_lower_of_metricDefect_bound_weak
      hK hg has htb hr φ hφ hφ₀ hz x
    intro y V
    have hh := (abs_le.mp (hB r ⟨has.trans_lt hr.1,hr.2.trans_le htb⟩ y V)).1
    linarith
  have hterminal : Tendsto (kernelHeatInformation g K s t φ x) (𝓝[<] t)
      (𝓝 (kernelHeatInformation g K s t φ x t)) := by
    apply ((kernelHeatInformation_continuousOn_positive hK hg has hst htb φ hφ hφ₀ x) t
      ⟨hst,le_rfl⟩).tendsto.mono_left
    calc
      𝓝[<] t = 𝓝[Ioo s t] t := (nhdsWithin_Ioo_eq_nhdsLT hst).symm
      _ ≤ 𝓝[Ioc s t] t := nhdsWithin_mono t Ioo_subset_Ioc_self
  have hh := intervalIntegral.weighted_dissipation_of_integrable hst
    (fun r hr => kernelHeatInformation_hasDerivAt hK hg has htb hr φ hφ hφ₀ hz x)
    (fun r hr => kernelHeatInformation_nonneg hK has hr.1.le hr.2.le htb φ hφ₀ x)
    (kernelEvolution_log_entropy hK hg has hst htb φ hφ hφ₀ x).1 hlow hterminal
  refine ⟨hh.1,hh.2.1,?_⟩
  rw [(entropy_conjugateKernel_eq_information hK hg has hst htb φ hφ hφ₀ x).2]
  rw [kernelHeatInformation_terminal] at hh
  exact hh.2.2.symm
/-- Zero actual observed dissipation under a super-Ricci metric inequality forces
vanishing of the actual logarithmic Hessian at the intermediate time. -/
theorem kernelInformationDissipation_zero_log_hessian_continuous
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (htb : t ≤ b) (hr : r ∈ Ioo s t)
    (φ : M → ℝ) (hφ : Continuous φ) (hφ₀ : ∀ y, 0 ≤ φ y) (hne : φ ≠ 0) (x : M)
    (hSR : ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (hz : kernelInformationDissipation g K s t φ x r = 0) :
    ∀ y, hessTensorAt (g r) (fun y => Real.log (kernelEvolution g K s φ r y)) y = 0 := by
  let u := kernelEvolution g K s φ
  let v := fun q y => Real.log (u q y)
  let d := heatInformationDissipation g s t u r
  have hst : s < t := hr.1.trans hr.2
  have hp (y : M) : 0 < u r y :=
    hK.kernelEvolution_pos has hr.1 (hr.2.le.trans htb) φ hφ hφ₀ hne y
  have hc : Continuous d := heatInformationDissipation_slice_continuous_weak
    hK hg has htb hr φ hφ hφ₀ hne
  have hb (y : M) : 0 ≤ derivWithin
      (fun q => (g q).inner y (gradientFun (g r) (v r) y) (gradientFun (g r) (v r) y))
      (Icc s t) r +
        2 * ricciTensor (g r) y (gradientFun (g r) (v r) y) (gradientFun (g r) (v r) y) := by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
    linarith [hSR y (gradientFun (g r) (v r) y)]
  have hbn (y : M) : 0 ≤ heatBochnerDissipation g s t v r y := by
    unfold heatBochnerDissipation
    linarith [normSq0S_nonneg (g r) y 2 (hessTensorAt (g r) (v r) y), hb y]
  have hn (y : M) : 0 ≤ d y := mul_nonneg (hp y).le (hbn y)
  have hd0 : d = 0 := by
    by_contra hne
    have hpositive := hK.kernelEvolution_pos (has.trans hr.1.le) hr.2 htb d hc hn hne x
    change 0 < kernelInformationDissipation g K s t φ x r at hpositive
    rw [hz] at hpositive
    exact (lt_irrefl 0) hpositive
  intro y
  apply (normSq0S_eq_zero_iff (g r) y 2 _).mp
  have he : d y = 0 := congrFun hd0 y
  change u r y * heatBochnerDissipation g s t v r y = 0 at he
  have heB := (mul_eq_zero.mp he).resolve_left (hp y).ne'
  unfold heatBochnerDissipation at heB
  have hh := normSq0S_nonneg (g r) y 2 (hessTensorAt (g r) (v r) y)
  linarith [hb y]

/-- Vanishing dissipation at every strict intermediate time forces constancy
of the initial datum via its genuine initial limit, without backward uniqueness. -/
theorem kernelInformationDissipation_zero_implies_constant_continuous [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) (hφ₀ : ∀ y, 0 ≤ φ y) (hne : φ ≠ 0) (x : M)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (hz : ∀ r ∈ Ioo s t, kernelInformationDissipation g K s t φ x r = 0) :
    ∃ c : ℝ, ∀ y, φ y = c := by
  have hu := hK.smoothPositiveTimeData s ⟨has,hst.trans_le htb⟩ φ hφ
  have hc (r : ℝ) (hr : r ∈ Ioo s t) : ∃ c : ℝ, ∀ y, kernelEvolution g K s φ r y = c := by
    have hp (y : M) : 0 < kernelEvolution g K s φ r y :=
      hK.kernelEvolution_pos has hr.1 (hr.2.le.trans htb) φ hφ hφ₀ hne y
    have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (kernelEvolution g K s φ r) := by
      apply contMDiffOn_univ.mp
      exact hu.curry_right.mono (fun y _ => ⟨⟨hr.1,hr.2.le.trans htb⟩,mem_univ y⟩)
    obtain ⟨c,hc⟩ := RicciFlow.Geometry.Operator.exists_eq_const_of_hessian_eq_zero
      (g r) (fun y => Real.log (kernelEvolution g K s φ r y))
      (contMDiffOn_univ.mp (hs.contMDiffOn.log (fun y _ => (hp y).ne')))
      (kernelInformationDissipation_zero_log_hessian_continuous hK hg has htb hr φ hφ hφ₀ hne x
        (hSR r hr) (hz r hr))
    refine ⟨Real.exp c,fun y => ?_⟩
    rw [← Real.exp_log (hp y),hc y]
  have ht (y : M) : Tendsto (fun r => kernelEvolution g K s φ r y) (𝓝[>] s) (𝓝 (φ y)) := by
    simpa only [nhdsWithin_Ioc_eq_nhdsGT (hst.trans_le htb)] using
      (hK.uniformInitial s ⟨has,hst.trans_le htb⟩ φ hφ).tendsto_at y
  let y₀ : M := Classical.arbitrary M
  refine ⟨φ y₀,fun y => ?_⟩
  have he : (fun r => kernelEvolution g K s φ r y) =ᶠ[𝓝[>] s]
      (fun r => kernelEvolution g K s φ r y₀) := by
    filter_upwards [Ioo_mem_nhdsGT hst] with r hr
    obtain ⟨c,hc⟩ := hc r hr
    exact (hc y).trans (hc y₀).symm
  exact tendsto_nhds_unique (ht y) ((ht y₀).congr' he.symm)
/-- The actual observed dissipation is continuous strictly after continuous
initial data, with no assertion of a finite initial dissipation value. -/
theorem kernelInformationDissipation_continuousOn_interior
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) (hφ₀ : ∀ y, 0 ≤ φ y) (x : M) :
    ContinuousOn (kernelInformationDissipation g K s t φ x) (Ioo s t) := by
  by_cases hne : φ = 0
  · subst φ
    have hz : kernelInformationDissipation g K s t 0 x = (fun _ => 0) := by
      funext r
      simp [kernelInformationDissipation,heatInformationDissipation,kernelEvolution]
    rw [hz]
    exact continuousOn_const
  let u := kernelEvolution g K s φ
  have hu := (hK.smoothPositiveTimeData s ⟨has,hst.trans_le htb⟩ φ hφ).mono
    (fun p (hp : p ∈ Ioo s t ×ˢ univ) => ⟨⟨hp.1.1,hp.1.2.le.trans htb⟩,hp.2⟩)
  let v := fun q y => Real.log (u q y)
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry v) (Ioo s t ×ˢ univ) :=
    hu.log (fun p hp => (hK.kernelEvolution_pos has hp.1.1
      (hp.1.2.le.trans htb) φ hφ hφ₀ hne p.2).ne')
  have hg' := hg.contMDiffOn.mono
    (fun p (hp : p ∈ Ioo s t ×ˢ univ) => ⟨⟨has.trans hp.1.1.le,hp.1.2.le.trans htb⟩,hp.2⟩)
  have hd : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (heatBochnerDissipation g s t v)) (Ioo s t ×ˢ univ) := by
    have hh := (((contMDiffOn_const (c := (2 : ℝ))).mul
      (RicciFlow.Geometry.Metric.Family.contMDiffOn_hessian_norm_sq
        g (uniqueDiffOn_Ioo s t) hg' hv)).add
      (RicciFlow.Geometry.Metric.Family.contMDiffOn_metric_derivWithin_gradient_pairing
        g (uniqueDiffOn_Ioo s t) hg' hv)).add
      ((contMDiffOn_const (c := (2 : ℝ))).mul
        (RicciFlow.Geometry.Metric.Family.contMDiffOn_ricci_gradient_pairing
          g (uniqueDiffOn_Ioo s t) hg' hv))
    apply hh.congr
    intro p hp
    dsimp only [Pi.add_apply,Pi.mul_apply,Function.uncurry,heatBochnerDissipation,v]
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hp.1.1 hp.1.2),
      derivWithin_of_mem_nhds (Ioo_mem_nhds hp.1.1 hp.1.2)]
  have h := hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x (J := Ioo s t)
    (fun r hr => ⟨has.trans hr.1.le,hr.2.le⟩)
    (heatInformationDissipation g s t u) (hu.mul hd).continuousOn
  apply h.congr
  intro r hr
  exact hK.kernelEvolution_eq_integral (has.trans hr.1.le) hr.2.le htb x _
/-- An integrable positive interior weight detects constant continuous
nonnegative data from zero observed logarithmic dissipation. -/
theorem kernelInformationDissipation_weighted_zero_implies_constant_continuous [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) (hφ₀ : ∀ y, 0 ≤ φ y) (x : M)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (w : ℝ → ℝ) (hw : ContinuousOn w (Ioo s t))
    (hi : IntervalIntegrable (fun r => w r * kernelInformationDissipation g K s t φ x r) volume s t)
    (hwpos : ∀ r ∈ Ioo s t, 0 < w r)
    (hz : (∫ r in s..t, w r * kernelInformationDissipation g K s t φ x r) = 0) :
    ∃ c : ℝ, ∀ y, φ y = c := by
  by_cases hne : φ = 0
  · exact ⟨0,fun y => congrFun hne y⟩
  apply kernelInformationDissipation_zero_implies_constant_continuous hK hg has hst htb
    φ hφ hφ₀ hne x hSR
  apply (intervalIntegral.weighted_integral_eq_zero_iff_of_integrable hst.le hw
    (kernelInformationDissipation_continuousOn_interior hK hg has hst htb φ hφ hφ₀ x)
    hi hwpos ?_).mp hz
  intro r hr
  apply kernelInformationDissipation_nonneg hK has htb ⟨hr.1.le,hr.2.le⟩ φ hφ₀ x
  intro y V
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
  exact hSR r hr y V

/-- Equality in reverse logarithmic Sobolev for continuous nonnegative data
is equivalent to constancy. Initial zeros and identically zero data are allowed. -/
theorem conjugateKernel_continuous_reverse_logSobolev_deficit_eq_zero_iff [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) (hφ₀ : ∀ y, 0 ≤ φ y) (x : M)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r) :
    (∫ y, φ y * Real.log (φ y) ∂conjugateKernelMeasure g K t x s) -
        (∫ y, φ y ∂conjugateKernelMeasure g K t x s) *
          Real.log (∫ y, φ y ∂conjugateKernelMeasure g K t x s) -
          (t-s)*kernelHeatInformation g K s t φ x t = 0 ↔ ∃ c : ℝ, ∀ y, φ y = c := by
  constructor
  · intro hz
    have hd := conjugateKernel_continuous_reverse_logSobolev_identity hK hg has hst htb φ hφ hφ₀ x
    apply kernelInformationDissipation_weighted_zero_implies_constant_continuous
      hK hg has hst htb φ hφ hφ₀ x hSR (fun r => r-s) (by fun_prop) hd.2.1
      (fun r hr => sub_pos.mpr hr.1)
    rw [← hd.2.2,← kernelHeatInformation_terminal]
    exact hz
  · rintro ⟨c,hc⟩
    have he : φ = fun _ => c := funext hc
    by_cases hc0 : c = 0
    · simp [he,hc0,kernelHeatInformation,kernelEvolution]
    have hcpos : 0 < c := lt_of_le_of_ne (by simpa only [hc x] using hφ₀ x) (Ne.symm hc0)
    rw [he]
    exact (conjugateKernel_reverse_logSobolev_deficit_eq_zero_iff hK hg has hst htb
      (fun _ => c) contMDiff_const (fun _ => hcpos) x hSR).mpr ⟨c,fun _ => rfl⟩

/-- The full continuous-data reverse information deficit is nonnegative on a
super-Ricci background, with no initial gradient or positive minimum assumed. -/
theorem conjugateKernel_continuous_reverse_logSobolev_deficit_nonneg
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) (hφ₀ : ∀ y, 0 ≤ φ y) (x : M)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r) :
    0 ≤ (∫ y, φ y * Real.log (φ y) ∂conjugateKernelMeasure g K t x s) -
        (∫ y, φ y ∂conjugateKernelMeasure g K t x s) *
          Real.log (∫ y, φ y ∂conjugateKernelMeasure g K t x s) -
          (t-s)*kernelHeatInformation g K s t φ x t := by
  rw [kernelHeatInformation_terminal]
  exact sub_nonneg.mpr (kernelEvolution_reverse_logSobolev hK hg has hst htb φ hφ hφ₀ hSR x)
end RicciFlow.Analysis.Heat.Evolving
