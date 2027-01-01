/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.InformationDissipation
import RicciFlow.Analysis.Heat.Evolving.LogSobolev
import RicciFlow.Analysis.Calculus.ClosedDissipation
import RicciFlow.Geometry.Operator.Hessian.Rigidity
/-!
# LogSobolevDeficits

Both signed logarithmic Sobolev deficits and compact connected rigidity.
Strictly positive smooth initial data, actual entropy and information,
and within-slab endpoint metric derivatives. No outer factor2.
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

/-- Exact signed reverse logarithmic Sobolev deficit. The Hessian coefficient
2 is inside the density; there is no additional outer factor 2. -/
theorem conjugateKernel_reverse_logSobolev_deficit
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφpos : ∀ y, 0 < φ y) (x : M) :
    (∫ y, φ y * Real.log (φ y) ∂conjugateKernelMeasure g K t x s) -
        (∫ y, φ y ∂conjugateKernelMeasure g K t x s) *
          Real.log (∫ y, φ y ∂conjugateKernelMeasure g K t x s) -
          (t-s)*kernelHeatInformation g K s t φ x t =
      ∫ r in s..t, (r-s)*kernelInformationDissipation g K s t φ x r := by
  have hne : φ ≠ 0 := by
    intro hz
    have hp := hφpos x
    simp only [hz, Pi.zero_apply, lt_self_iff_false] at hp
  have h := intervalIntegral.reverse_weighted_dissipation_closed hst.le
    (kernelHeatInformation_continuousOn hK hg has hst htb φ hφ hφpos x)
    (kernelInformationDissipation_continuousOn hK hg has hst htb φ hφ hφpos x)
    (fun r hr => kernelHeatInformation_hasDerivAt hK hg has htb hr φ hφ.continuous
      (fun y => (hφpos y).le) hne x)
  rw [(entropy_conjugateKernel_eq_information hK hg has hst htb φ hφ.continuous
    (fun y => (hφpos y).le) x).2]
  exact h

/-- Exact signed forward logarithmic Sobolev deficit. The Hessian coefficient
2 is inside the density; there is no additional outer factor 2. -/
theorem conjugateKernel_forward_logSobolev_deficit
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφpos : ∀ y, 0 < φ y) (x : M) :
    (t-s)*kernelHeatInformation g K s t φ x s -
      ((∫ y, φ y * Real.log (φ y) ∂conjugateKernelMeasure g K t x s) -
        (∫ y, φ y ∂conjugateKernelMeasure g K t x s) *
          Real.log (∫ y, φ y ∂conjugateKernelMeasure g K t x s)) =
      ∫ r in s..t, (t-r)*kernelInformationDissipation g K s t φ x r := by
  have hne : φ ≠ 0 := by
    intro hz
    have hp := hφpos x
    simp only [hz, Pi.zero_apply, lt_self_iff_false] at hp
  have h := intervalIntegral.forward_weighted_dissipation_closed hst.le
    (kernelHeatInformation_continuousOn hK hg has hst htb φ hφ hφpos x)
    (kernelInformationDissipation_continuousOn hK hg has hst htb φ hφ hφpos x)
    (fun r hr => kernelHeatInformation_hasDerivAt hK hg has htb hr φ hφ.continuous
      (fun y => (hφpos y).le) hne x)
  rw [(entropy_conjugateKernel_eq_information hK hg has hst htb φ hφ.continuous
    (fun y => (hφpos y).le) x).2]
  exact h

/-- Zero actual observed dissipation under a super-Ricci metric inequality forces
vanishing of the actual logarithmic Hessian at the intermediate time. -/
theorem kernelInformationDissipation_zero_log_hessian
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (htb : t ≤ b) (hr : r ∈ Ioo s t)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφpos : ∀ y, 0 < φ y) (x : M)
    (hSR : ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (hz : kernelInformationDissipation g K s t φ x r = 0) :
    ∀ y, hessTensorAt (g r) (fun y => Real.log (kernelEvolution g K s φ r y)) y = 0 := by
  let u := kernelEvolution g K s φ
  let v := fun q y => Real.log (u q y)
  let d := heatInformationDissipation g s t u r
  have hst : s < t := hr.1.trans hr.2
  have hp (y : M) : 0 < u r y :=
    hK.kernelEvolution_pos_of_pos has hr.1.le (hr.2.le.trans htb) φ hφ.continuous hφpos y
  have hd := heatInformationDissipation_contMDiffOn hK hg has hst htb φ hφ hφpos
  have hc : Continuous d := continuousOn_univ.mp
    (hd.continuousOn.comp (f := fun y : M => (r, y)) (s := univ)
      (continuous_const.prodMk continuous_id).continuousOn
      (fun y _ => ⟨⟨hr.1.le,hr.2.le⟩,mem_univ y⟩))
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
theorem kernelInformationDissipation_zero_implies_constant [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφpos : ∀ y, 0 < φ y) (x : M)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (hz : ∀ r ∈ Ioo s t, kernelInformationDissipation g K s t φ x r = 0) :
    ∃ c : ℝ, ∀ y, φ y = c := by
  have hu := hK.smoothInitial s ⟨has,hst.trans_le htb⟩ φ hφ
  have hc (r : ℝ) (hr : r ∈ Ioo s t) : ∃ c : ℝ, ∀ y, kernelEvolution g K s φ r y = c := by
    have hp (y : M) : 0 < kernelEvolution g K s φ r y :=
      hK.kernelEvolution_pos_of_pos has hr.1.le (hr.2.le.trans htb) φ hφ.continuous hφpos y
    have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (kernelEvolution g K s φ r) := by
      apply contMDiffOn_univ.mp
      exact hu.curry_right.mono (fun y _ => ⟨⟨hr.1.le,hr.2.le.trans htb⟩,mem_univ y⟩)
    obtain ⟨c,hc⟩ := RicciFlow.Geometry.Operator.exists_eq_const_of_hessian_eq_zero
      (g r) (fun y => Real.log (kernelEvolution g K s φ r y))
      (contMDiffOn_univ.mp (hs.contMDiffOn.log (fun y _ => (hp y).ne')))
      (kernelInformationDissipation_zero_log_hessian hK hg has htb hr φ hφ hφpos x
        (hSR r hr) (hz r hr))
    refine ⟨Real.exp c,fun y => ?_⟩
    rw [← Real.exp_log (hp y),hc y]
  have ht (y : M) : Tendsto (fun r => kernelEvolution g K s φ r y) (𝓝[>] s) (𝓝 (φ y)) := by
    simpa only [nhdsWithin_Ioc_eq_nhdsGT (hst.trans_le htb)] using
      (hK.uniformInitial s ⟨has,hst.trans_le htb⟩ φ hφ.continuous).tendsto_at y
  let y₀ : M := Classical.arbitrary M
  refine ⟨φ y₀,fun y => ?_⟩
  have he : (fun r => kernelEvolution g K s φ r y) =ᶠ[𝓝[>] s]
      (fun r => kernelEvolution g K s φ r y₀) := by
    filter_upwards [Ioo_mem_nhdsGT hst] with r hr
    obtain ⟨c,hc⟩ := hc r hr
    exact (hc y).trans (hc y₀).symm
  exact tendsto_nhds_unique (ht y) ((ht y₀).congr' he.symm)
/-- The actual information dissipation is nonnegative under the actual
within-slab super-Ricci metric inequality. -/
theorem kernelInformationDissipation_nonneg
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (htb : t ≤ b) (hr : r ∈ Icc s t)
    (φ : M → ℝ) (hφ₀ : ∀ y, 0 ≤ φ y) (x : M)
    (hSR : ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ derivWithin (fun q => (g q).inner y V V) (Icc s t) r) :
    0 ≤ kernelInformationDissipation g K s t φ x r := by
  unfold kernelInformationDissipation
  rw [hK.kernelEvolution_eq_integral (has.trans hr.1) hr.2 htb]
  apply integral_nonneg
  intro y
  unfold heatInformationDissipation
  apply mul_nonneg
  · rw [hK.kernelEvolution_eq_integral has hr.1 (hr.2.trans htb)]
    exact integral_nonneg hφ₀
  · unfold heatBochnerDissipation
    have hh := normSq0S_nonneg (g r) y 2
      (hessTensorAt (g r) (fun z => Real.log (kernelEvolution g K s φ r z)) y)
    linarith [hSR y (gradientFun (g r) (fun z => Real.log (kernelEvolution g K s φ r z)) y)]

/-- Any continuous positive interior time weight detects constant initial data
from zero actual nonnegative logarithmic dissipation. -/
theorem kernelInformationDissipation_weighted_zero_implies_constant [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφpos : ∀ y, 0 < φ y) (x : M)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (w : ℝ → ℝ) (hw : ContinuousOn w (Icc s t))
    (hwpos : ∀ r ∈ Ioo s t, 0 < w r)
    (hz : (∫ r in s..t, w r * kernelInformationDissipation g K s t φ x r) = 0) :
    ∃ c : ℝ, ∀ y, φ y = c := by
  apply kernelInformationDissipation_zero_implies_constant hK hg has hst htb φ hφ hφpos x hSR
  apply (intervalIntegral.weighted_integral_eq_zero_iff hst.le hw
    (kernelInformationDissipation_continuousOn hK hg has hst htb φ hφ hφpos x) hwpos ?_).mp hz
  intro r hr
  apply kernelInformationDissipation_nonneg hK has htb ⟨hr.1.le,hr.2.le⟩ φ
    (fun y => (hφpos y).le) x
  intro y V
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
  exact hSR r hr y V

omit [I.Boundaryless] in
private theorem constant_information
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (htb : t ≤ b) (hr : r ∈ Icc s t)
    (c : ℝ) (x : M) : kernelHeatInformation g K s t (fun _ => c) x r = 0 := by
  have he : kernelEvolution g K s (fun _ : M => c) r = (fun _ => c) := by
    funext y
    have h := hK.kernelEvolution_mem_Icc has hr.1 (hr.2.trans htb) (fun _ : M => c)
      continuous_const (fun _ => ⟨le_rfl,le_rfl⟩) y
    exact le_antisymm h.2 h.1
  unfold kernelHeatInformation
  rw [he]
  have hf : (fun y => (g r).inner y (gradientFun (g r) (fun _ : M => c) y)
      (gradientFun (g r) (fun _ : M => c) y) / c) = (fun _ => 0) := by
    funext y
    rw [gradientFun_const]
    simp
  rw [hf,hK.kernelEvolution_eq_integral (has.trans hr.1) hr.2 htb]
  simp

/-- Zero reverse logarithmic Sobolev deficit is equivalent to constant
positive smooth initial data on a compact connected super-Ricci background. -/
theorem conjugateKernel_reverse_logSobolev_deficit_eq_zero_iff [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφpos : ∀ y, 0 < φ y) (x : M)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r) :
    (∫ y, φ y * Real.log (φ y) ∂conjugateKernelMeasure g K t x s) -
        (∫ y, φ y ∂conjugateKernelMeasure g K t x s) *
          Real.log (∫ y, φ y ∂conjugateKernelMeasure g K t x s) -
          (t-s)*kernelHeatInformation g K s t φ x t = 0 ↔ ∃ c : ℝ, ∀ y, φ y = c := by
  constructor
  · intro hz
    apply kernelInformationDissipation_weighted_zero_implies_constant hK hg has hst htb
      φ hφ hφpos x hSR (fun r => r-s) (by fun_prop)
      (fun r hr => sub_pos.mpr hr.1)
    rw [← conjugateKernel_reverse_logSobolev_deficit hK hg has hst htb φ hφ hφpos x]
    exact hz
  · rintro ⟨c,hc⟩
    have he : φ = fun _ => c := funext hc
    rw [he,constant_information hK has htb ⟨hst.le,le_rfl⟩ c x]
    let := hK.isProbabilityMeasure_conjugate has hst.le htb x
    simp

/-- Zero forward logarithmic Sobolev deficit is equivalent to constant
positive smooth initial data on a compact connected super-Ricci background. -/
theorem conjugateKernel_forward_logSobolev_deficit_eq_zero_iff [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφpos : ∀ y, 0 < φ y) (x : M)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r) :
    (t-s)*kernelHeatInformation g K s t φ x s -
      ((∫ y, φ y * Real.log (φ y) ∂conjugateKernelMeasure g K t x s) -
        (∫ y, φ y ∂conjugateKernelMeasure g K t x s) *
          Real.log (∫ y, φ y ∂conjugateKernelMeasure g K t x s)) = 0 ↔ ∃ c : ℝ, ∀ y, φ y = c := by
  constructor
  · intro hz
    apply kernelInformationDissipation_weighted_zero_implies_constant hK hg has hst htb
      φ hφ hφpos x hSR (fun r => t-r) (by fun_prop)
      (fun r hr => sub_pos.mpr hr.2)
    rw [← conjugateKernel_forward_logSobolev_deficit hK hg has hst htb φ hφ hφpos x]
    exact hz
  · rintro ⟨c,hc⟩
    have he : φ = fun _ => c := funext hc
    rw [he,constant_information hK has htb ⟨le_rfl,hst.le⟩ c x]
    let := hK.isProbabilityMeasure_conjugate has hst.le htb x
    simp

/-- Both actual signed logarithmic deficits are nonnegative under super-Ricci. -/
theorem conjugateKernel_logSobolev_deficits_nonneg
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφpos : ∀ y, 0 < φ y) (x : M)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r) :
    (0 ≤ (∫ y, φ y * Real.log (φ y) ∂conjugateKernelMeasure g K t x s) -
        (∫ y, φ y ∂conjugateKernelMeasure g K t x s) *
          Real.log (∫ y, φ y ∂conjugateKernelMeasure g K t x s) -
          (t-s)*kernelHeatInformation g K s t φ x t) ∧
    (0 ≤ (t-s)*kernelHeatInformation g K s t φ x s -
      ((∫ y, φ y * Real.log (φ y) ∂conjugateKernelMeasure g K t x s) -
        (∫ y, φ y ∂conjugateKernelMeasure g K t x s) *
          Real.log (∫ y, φ y ∂conjugateKernelMeasure g K t x s))) := by
  have hb := kernelEvolution_two_logSobolev hK hg has hst htb φ hφ hφpos hSR x
  constructor
  · rw [kernelHeatInformation_terminal]
    exact sub_nonneg.mpr hb.1
  · rw [kernelHeatInformation_initial,hK.kernelEvolution_eq_integral has hst.le htb]
    exact sub_nonneg.mpr hb.2
end RicciFlow.Analysis.Heat.Evolving
