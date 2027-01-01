/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.DefectBound
import RicciFlow.Analysis.Calculus.WeightedDissipationRigidity
import RicciFlow.Analysis.Calculus.WeightedDissipation
import RicciFlow.Analysis.Heat.Evolving.PoincareDeficits
/-!
# ContinuousReversePoincare

Exact signed reverse Poincare deficit for continuous initial data.
The actual weighted trace,absolute integrability and equality classification
are proved with the same supplied K,hK and no initial gradient hypothesis.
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

omit [CompactSpace M] in
/-- The actual Bochner density at one time is continuous for any smooth spatial
test. No heat equation or initial-time regularity of a heat solution is needed. -/
theorem heatBochnerDissipation_slice_continuous
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t r : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hr : r ∈ Icc s t) (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) :
    Continuous (heatBochnerDissipation g s t (fun _ => ψ) r) := by
  have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (fun _ : ℝ => ψ)) (Icc s t ×ˢ univ) :=
    (hψ.comp contMDiff_snd).contMDiffOn
  have hd := heatBochnerDissipation_contMDiffOn g hst
    (hg.contMDiffOn.mono (fun p hp => ⟨⟨has.trans hp.1.1,hp.1.2.trans htb⟩,hp.2⟩)) hu
  apply continuousOn_univ.mp
  exact hd.continuousOn.comp (f := fun y : M => (r,y)) (s := univ)
    (continuous_const.prodMk continuous_id).continuousOn (fun y _ => ⟨hr,mem_univ y⟩)

/-- Actual pointwise metric-defect control gives the observed signed lower
bound for continuous initial data, without assuming its initial gradient. -/
theorem kernelHeatDissipation_lower_of_metricDefect_bound
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r C : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (htb : t ≤ b) (hr : r ∈ Ioo s t)
    (φ : M → ℝ) (hφ : Continuous φ) (x : M)
    (hB : ∀ (y : M) (V : TangentSpace I y),
      -C * (g r).inner y V V ≤ deriv (fun q => (g q).inner y V V) r +
        2 * ricciTensor (g r) y V V) :
    -C * kernelHeatEnergy g K s t φ x r ≤ kernelHeatDissipation g K s t φ x r := by
  have hst : s < t := hr.1.trans hr.2
  let u := kernelEvolution g K s φ r
  have hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u := by
    apply contMDiffOn_univ.mp
    exact (hK.smoothPositiveTimeData s ⟨has,hst.trans_le htb⟩ φ hφ).curry_right.mono
      (fun y _ => ⟨⟨hr.1,hr.2.le.trans htb⟩,mem_univ y⟩)
  have hcD := heatBochnerDissipation_slice_continuous hg has hst htb
    ⟨hr.1.le,hr.2.le⟩ u hu
  have hcA : Continuous (fun y => (g r).inner y (gradientFun (g r) u y)
      (gradientFun (g r) u y)) := by
    have hh := hK.kernelEvolution_gradient_energy_continuousOn hg
      ⟨has,hst.trans_le htb⟩ φ hφ
    exact continuousOn_univ.mp (hh.comp (f := fun y : M => (r,y)) (s := univ)
      (continuous_const.prodMk continuous_id).continuousOn
      (fun y _ => ⟨⟨hr.1,hr.2.le.trans htb⟩,mem_univ y⟩))
  let := hK.isProbabilityMeasure_conjugate (has.trans hr.1.le) hr.2.le htb x
  have hiD := hcD.integrable_of_hasCompactSupport
    (μ := conjugateKernelMeasure g K t x r) (HasCompactSupport.of_compactSpace _)
  have hiA := hcA.integrable_of_hasCompactSupport
    (μ := conjugateKernelMeasure g K t x r) (HasCompactSupport.of_compactSpace _)
  rw [kernelHeatEnergy,kernelHeatDissipation,
    hK.kernelEvolution_eq_integral (has.trans hr.1.le) hr.2.le htb,
    hK.kernelEvolution_eq_integral (has.trans hr.1.le) hr.2.le htb,
    ← integral_const_mul]
  apply integral_mono (hiA.const_mul (-C)) hiD
  intro y
  change -C * (g r).inner y (gradientFun (g r) u y) (gradientFun (g r) u y) ≤
    heatBochnerDissipation g s t (fun _ => u) r y
  unfold heatBochnerDissipation
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
  linarith [hB y (gradientFun (g r) u y),normSq0S_nonneg (g r) y 2 (hessTensorAt (g r) u y)]

/-- Full exact reverse Poincare deficit for continuous data, with the genuine
zero weighted initial trace and automatic absolute weighted integrability. -/
theorem conjugateKernel_continuous_reverse_poincare_deficit
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) (x : M) :
    Tendsto (fun r => (r-s)*kernelHeatEnergy g K s t φ x r) (𝓝[>] s) (𝓝 0) ∧
    IntervalIntegrable (fun r => (r-s)*kernelHeatDissipation g K s t φ x r) volume s t ∧
    ProbabilityTheory.variance φ (conjugateKernelMeasure g K t x s) -
        2*(t-s)*(g t).inner x (gradientFun (g t) (kernelEvolution g K s φ t) x)
          (gradientFun (g t) (kernelEvolution g K s φ t) x) =
      2*∫ r in s..t, (r-s)*kernelHeatDissipation g K s t φ x r := by
  obtain ⟨C,hC,hB⟩ := hg.exists_metricDefect_bound ((has.trans_lt hst).trans_le htb)
  have hlow (r : ℝ) (hr : r ∈ Ioo s t) :
      -C * kernelHeatEnergy g K s t φ x r ≤ kernelHeatDissipation g K s t φ x r := by
    apply kernelHeatDissipation_lower_of_metricDefect_bound hK hg has htb hr φ hφ x
    intro y V
    have hh := (abs_le.mp (hB r ⟨has.trans_lt hr.1,hr.2.trans_le htb⟩ y V)).1
    linarith
  have hterminal : Tendsto (kernelHeatEnergy g K s t φ x) (𝓝[<] t)
      (𝓝 (kernelHeatEnergy g K s t φ x t)) := by
    apply ((kernelHeatEnergy_continuousOn_positive hK hg has hst htb φ hφ x) t
      ⟨hst,le_rfl⟩).tendsto.mono_left
    calc
      𝓝[<] t = 𝓝[Ioo s t] t := (nhdsWithin_Ioo_eq_nhdsLT hst).symm
      _ ≤ 𝓝[Ioc s t] t := nhdsWithin_mono t Ioo_subset_Ioc_self
  have hh := intervalIntegral.weighted_dissipation_of_integrable hst
    (fun r hr => kernelHeatEnergy_hasDerivAt hK hg has htb hr φ hφ x)
    (fun r hr => kernelHeatEnergy_nonneg hK has hr.1.le hr.2.le htb φ x)
    (kernelEvolution_variance_energy hK hg has hst htb φ hφ x).1 hlow hterminal
  refine ⟨hh.1,hh.2.1,?_⟩
  rw [variance_conjugateKernel_eq_energy hK hg has hst htb φ hφ x]
  rw [kernelHeatEnergy_terminal] at hh
  linarith [hh.2.2]
/-- The actual observed dissipation is continuous strictly after continuous
initial data, with no assertion of a finite initial dissipation value. -/
theorem kernelHeatDissipation_continuousOn_interior
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) (x : M) :
    ContinuousOn (kernelHeatDissipation g K s t φ x) (Ioo s t) := by
  let u := kernelEvolution g K s φ
  have hu := (hK.smoothPositiveTimeData s ⟨has,hst.trans_le htb⟩ φ hφ).mono
    (fun p (hp : p ∈ Ioo s t ×ˢ univ) => ⟨⟨hp.1.1,hp.1.2.le.trans htb⟩,hp.2⟩)
  have hg' := hg.contMDiffOn.mono
    (fun p (hp : p ∈ Ioo s t ×ˢ univ) => ⟨⟨has.trans hp.1.1.le,hp.1.2.le.trans htb⟩,hp.2⟩)
  have hd : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (heatBochnerDissipation g s t u)) (Ioo s t ×ˢ univ) := by
    have hh := (((contMDiffOn_const (c := (2 : ℝ))).mul
      (RicciFlow.Geometry.Metric.Family.contMDiffOn_hessian_norm_sq
        g (uniqueDiffOn_Ioo s t) hg' hu)).add
      (RicciFlow.Geometry.Metric.Family.contMDiffOn_metric_derivWithin_gradient_pairing
        g (uniqueDiffOn_Ioo s t) hg' hu)).add
      ((contMDiffOn_const (c := (2 : ℝ))).mul
        (RicciFlow.Geometry.Metric.Family.contMDiffOn_ricci_gradient_pairing
          g (uniqueDiffOn_Ioo s t) hg' hu))
    apply hh.congr
    intro p hp
    dsimp only [Pi.add_apply,Pi.mul_apply,Function.uncurry,heatBochnerDissipation,u]
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hp.1.1 hp.1.2),
      derivWithin_of_mem_nhds (Ioo_mem_nhds hp.1.1 hp.1.2)]
  have h := hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x (J := Ioo s t)
    (fun r hr => ⟨has.trans hr.1.le,hr.2.le⟩)
    (heatBochnerDissipation g s t u) hd.continuousOn
  apply h.congr
  intro r hr
  exact hK.kernelEvolution_eq_integral (has.trans hr.1.le) hr.2.le htb x _
/-- Zero actual observed dissipation under a super-Ricci metric inequality forces
vanishing of the actual spatial Hessian at the intermediate time. -/
theorem kernelHeatDissipation_zero_hessian_continuous
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (htb : t ≤ b) (hr : r ∈ Ioo s t)
    (φ : M → ℝ) (hφ : Continuous φ) (x : M)
    (hSR : ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (hz : kernelHeatDissipation g K s t φ x r = 0) :
    ∀ y, hessTensorAt (g r) (kernelEvolution g K s φ r) y = 0 := by
  let u := kernelEvolution g K s φ
  let d := heatBochnerDissipation g s t u r
  have hst : s < t := hr.1.trans hr.2
  have hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u r) := by
    apply contMDiffOn_univ.mp
    exact (hK.smoothPositiveTimeData s ⟨has,hst.trans_le htb⟩ φ hφ).curry_right.mono
      (fun y _ => ⟨⟨hr.1,hr.2.le.trans htb⟩,mem_univ y⟩)
  have hc : Continuous d := heatBochnerDissipation_slice_continuous hg has hst htb
    ⟨hr.1.le,hr.2.le⟩ (u r) hu
  have hb (y : M) : 0 ≤ derivWithin
      (fun q => (g q).inner y (gradientFun (g r) (u r) y) (gradientFun (g r) (u r) y))
      (Icc s t) r +
        2 * ricciTensor (g r) y (gradientFun (g r) (u r) y) (gradientFun (g r) (u r) y) := by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
    linarith [hSR y (gradientFun (g r) (u r) y)]
  have hn (y : M) : 0 ≤ d y := by
    dsimp only [d, heatBochnerDissipation]
    have hh := normSq0S_nonneg (g r) y 2 (hessTensorAt (g r) (u r) y)
    linarith [hb y]
  have hd0 : d = 0 := by
    by_contra hne
    have hp := hK.kernelEvolution_pos (has.trans hr.1.le) hr.2 htb d hc hn hne x
    change 0 < kernelHeatDissipation g K s t φ x r at hp
    rw [hz] at hp
    exact (lt_irrefl 0) hp
  intro y
  apply (normSq0S_eq_zero_iff (g r) y 2 _).mp
  have he : d y = 0 := congrFun hd0 y
  dsimp only [d, heatBochnerDissipation] at he
  have hh := normSq0S_nonneg (g r) y 2 (hessTensorAt (g r) (u r) y)
  linarith [hb y]

/-- Vanishing dissipation at every strict intermediate time forces constancy
of the initial datum via its genuine initial limit, without backward uniqueness. -/
theorem kernelHeatDissipation_zero_implies_constant_continuous [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) (x : M)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (hz : ∀ r ∈ Ioo s t, kernelHeatDissipation g K s t φ x r = 0) :
    ∃ c : ℝ, ∀ y, φ y = c := by
  have hu := hK.smoothPositiveTimeData s ⟨has,hst.trans_le htb⟩ φ hφ
  have hc (r : ℝ) (hr : r ∈ Ioo s t) : ∃ c : ℝ, ∀ y, kernelEvolution g K s φ r y = c := by
    apply RicciFlow.Geometry.Operator.exists_eq_const_of_hessian_eq_zero
      (g r) (kernelEvolution g K s φ r)
    · apply contMDiffOn_univ.mp
      exact hu.curry_right.mono (fun y _ => ⟨⟨hr.1,hr.2.le.trans htb⟩,mem_univ y⟩)
    · exact kernelHeatDissipation_zero_hessian_continuous
        hK hg has htb hr φ hφ x (hSR r hr) (hz r hr)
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
/-- Equality in reverse Poincare for a merely continuous initial datum is
exactly constancy on a compact connected super-Ricci background. -/
theorem conjugateKernel_continuous_reverse_poincare_eq_iff [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) (x : M)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r) :
    2*(t-s)*(g t).inner x (gradientFun (g t) (kernelEvolution g K s φ t) x)
        (gradientFun (g t) (kernelEvolution g K s φ t) x) =
      ProbabilityTheory.variance φ (conjugateKernelMeasure g K t x s) ↔
        ∃ c : ℝ, ∀ y, φ y = c := by
  constructor
  · intro he
    have hd := conjugateKernel_continuous_reverse_poincare_deficit hK hg has hst htb φ hφ x
    have hz : (∫ r in s..t, (r-s)*kernelHeatDissipation g K s t φ x r) = 0 := by
      linarith [hd.2.2]
    apply kernelHeatDissipation_zero_implies_constant_continuous hK hg has hst htb φ hφ x hSR
    apply (intervalIntegral.weighted_integral_eq_zero_iff_of_integrable hst.le (by fun_prop)
      (kernelHeatDissipation_continuousOn_interior hK hg has hst htb φ hφ x)
      hd.2.1 (fun r hr => sub_pos.mpr hr.1) ?_).mp hz
    intro r hr
    apply kernelHeatDissipation_nonneg hK has htb ⟨hr.1.le,hr.2.le⟩ φ x
    intro y V
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
    exact hSR r hr y V
  · rintro ⟨c,hc⟩
    have he : φ = fun _ => c := funext hc
    rw [he]
    exact (conjugateKernel_reverse_poincare_eq_iff hK hg has hst htb
      (fun _ => c) contMDiff_const x hSR).mpr ⟨c,fun _ => rfl⟩
end RicciFlow.Analysis.Heat.Evolving
