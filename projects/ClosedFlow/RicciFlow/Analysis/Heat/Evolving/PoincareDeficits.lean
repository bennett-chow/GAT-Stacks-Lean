/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.ClosedDissipation
import RicciFlow.Geometry.Operator.Hessian.Rigidity
import RicciFlow.Analysis.Heat.Evolving.EnergyInterpolation
import RicciFlow.Analysis.Heat.Evolving.Poincare
import RicciFlow.Analysis.Heat.Evolving.KernelEntropy
/-!
# PoincareDeficits

Exact forward and reverse Poincare deficits and equality iff constant.
All kernel results are conditional on the same explicit K,hK. No existence
construction, backward uniqueness, or uniform gap is assumed.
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
open RicciFlow.Geometry.Operator
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Exact reverse Poincare deficit; the weight vanishes at the initial time. -/
theorem conjugateKernel_reverse_poincare_deficit
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M) :
    ProbabilityTheory.variance φ (conjugateKernelMeasure g K t x s) -
        2*(t-s)*(g t).inner x (gradientFun (g t) (kernelEvolution g K s φ t) x)
          (gradientFun (g t) (kernelEvolution g K s φ t) x) =
      2 * ∫ r in s..t, (r-s)*kernelHeatDissipation g K s t φ x r := by
  have h := intervalIntegral.reverse_weighted_dissipation_closed hst.le
    (kernelHeatEnergy_continuousOn hK hg has hst htb φ hφ x)
    (kernelHeatDissipation_continuousOn hK hg has hst htb φ hφ x)
    (fun r hr => kernelHeatEnergy_hasDerivAt hK hg has htb hr φ hφ.continuous x)
  rw [kernelHeatEnergy_terminal] at h
  rw [variance_conjugateKernel_eq_energy hK hg has hst htb φ hφ.continuous x]
  linarith

/-- Exact forward Poincare deficit; the weight vanishes at the terminal time. -/
theorem conjugateKernel_forward_poincare_deficit
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M) :
    2*(t-s)*kernelEvolution g K s
        (fun y => (g s).inner y (gradientFun (g s) φ y) (gradientFun (g s) φ y)) t x -
        ProbabilityTheory.variance φ (conjugateKernelMeasure g K t x s) =
      2 * ∫ r in s..t, (t-r)*kernelHeatDissipation g K s t φ x r := by
  have h := intervalIntegral.forward_weighted_dissipation_closed hst.le
    (kernelHeatEnergy_continuousOn hK hg has hst htb φ hφ x)
    (kernelHeatDissipation_continuousOn hK hg has hst htb φ hφ x)
    (fun r hr => kernelHeatEnergy_hasDerivAt hK hg has htb hr φ hφ.continuous x)
  rw [kernelHeatEnergy_initial] at h
  rw [variance_conjugateKernel_eq_energy hK hg has hst htb φ hφ.continuous x]
  linarith
/-- Zero actual observed dissipation under a super-Ricci metric inequality forces
vanishing of the actual spatial Hessian at the intermediate time. -/
theorem kernelHeatDissipation_zero_hessian
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (htb : t ≤ b) (hr : r ∈ Ioo s t)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M)
    (hSR : ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (hz : kernelHeatDissipation g K s t φ x r = 0) :
    ∀ y, hessTensorAt (g r) (kernelEvolution g K s φ r) y = 0 := by
  let u := kernelEvolution g K s φ
  let d := heatBochnerDissipation g s t u r
  have hst : s < t := hr.1.trans hr.2
  have hd := heatBochnerDissipation_contMDiffOn g hst
    (hg.contMDiffOn.mono (fun p hp => ⟨⟨has.trans hp.1.1,hp.1.2.trans htb⟩,hp.2⟩))
    ((hK.smoothInitial s ⟨has,hst.trans_le htb⟩ φ hφ).mono
      (fun p hp => ⟨⟨hp.1.1,hp.1.2.trans htb⟩,hp.2⟩))
  have hc : Continuous d := continuousOn_univ.mp
    (hd.continuousOn.comp (f := fun y : M => (r, y)) (s := univ)
      (continuous_const.prodMk continuous_id).continuousOn
      (fun y _ => ⟨⟨hr.1.le,hr.2.le⟩,mem_univ y⟩))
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
theorem kernelHeatDissipation_zero_implies_constant [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (hz : ∀ r ∈ Ioo s t, kernelHeatDissipation g K s t φ x r = 0) :
    ∃ c : ℝ, ∀ y, φ y = c := by
  have hu := hK.smoothInitial s ⟨has,hst.trans_le htb⟩ φ hφ
  have hc (r : ℝ) (hr : r ∈ Ioo s t) : ∃ c : ℝ, ∀ y, kernelEvolution g K s φ r y = c := by
    apply exists_eq_const_of_hessian_eq_zero (g r) (kernelEvolution g K s φ r)
    · apply contMDiffOn_univ.mp
      exact hu.curry_right.mono (fun y _ => ⟨⟨hr.1.le,hr.2.le.trans htb⟩,mem_univ y⟩)
    · exact kernelHeatDissipation_zero_hessian hK hg has htb hr φ hφ x (hSR r hr) (hz r hr)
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
/-- A positive time weight detects constancy of the initial datum from actual
super-Ricci dissipation. Endpoint weights may vanish. -/
theorem kernelHeatDissipation_weighted_zero_implies_constant [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (w : ℝ → ℝ) (hw : ContinuousOn w (Icc s t))
    (hwpos : ∀ r ∈ Ioo s t, 0 < w r)
    (hz : (∫ r in s..t, w r * kernelHeatDissipation g K s t φ x r) = 0) :
    ∃ c : ℝ, ∀ y, φ y = c := by
  apply kernelHeatDissipation_zero_implies_constant hK hg has hst htb φ hφ x hSR
  apply (intervalIntegral.weighted_integral_eq_zero_iff hst.le hw
    (kernelHeatDissipation_continuousOn hK hg has hst htb φ hφ x) hwpos ?_).mp hz
  intro r hr
  apply kernelHeatDissipation_nonneg hK has htb ⟨hr.1.le,hr.2.le⟩ φ x
  intro y V
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
  exact hSR r hr y V

omit [I.Boundaryless] in
private theorem constant_poincare_quantities
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (c : ℝ) (x : M) :
    ProbabilityTheory.variance (fun _ : M => c) (conjugateKernelMeasure g K t x s) = 0 ∧
    (g t).inner x (gradientFun (g t) (kernelEvolution g K s (fun _ => c) t) x)
      (gradientFun (g t) (kernelEvolution g K s (fun _ => c) t) x) = 0 ∧
    kernelEvolution g K s (fun y => (g s).inner y
      (gradientFun (g s) (fun _ => c) y) (gradientFun (g s) (fun _ => c) y)) t x = 0 := by
  let := hK.isProbabilityMeasure_conjugate has hst htb x
  have he : kernelEvolution g K s (fun _ : M => c) t = (fun _ => c) := by
    funext y
    have h := hK.kernelEvolution_mem_Icc has hst htb (fun _ : M => c)
      continuous_const (fun _ => ⟨le_rfl,le_rfl⟩) y
    exact le_antisymm h.2 h.1
  constructor
  · simp [ProbabilityTheory.variance, ProbabilityTheory.evariance]
  constructor
  · rw [he, gradientFun_const]
    simp
  · have hf : (fun y => (g s).inner y (gradientFun (g s) (fun _ : M => c) y)
        (gradientFun (g s) (fun _ : M => c) y)) = (fun _ => 0) := by
      funext y
      rw [gradientFun_const]
      simp
    rw [hf, hK.kernelEvolution_eq_integral has hst htb]
    simp

/-- Equality in the reverse kernel Poincare bound holds exactly for constant
smooth data on a compact connected super-Ricci background. -/
theorem conjugateKernel_reverse_poincare_eq_iff [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r) :
    2*(t-s)*(g t).inner x (gradientFun (g t) (kernelEvolution g K s φ t) x)
        (gradientFun (g t) (kernelEvolution g K s φ t) x) =
      ProbabilityTheory.variance φ (conjugateKernelMeasure g K t x s) ↔ ∃ c : ℝ, ∀ y, φ y = c := by
  constructor
  · intro he
    apply kernelHeatDissipation_weighted_zero_implies_constant hK hg has hst htb φ hφ x hSR
      (fun r => r-s) (by fun_prop) (fun r hr => sub_pos.mpr hr.1)
    have hd := conjugateKernel_reverse_poincare_deficit hK hg has hst htb φ hφ x
    linarith
  · rintro ⟨c,hc⟩
    have hφeq : φ = fun _ => c := funext hc
    rw [hφeq]
    have h := constant_poincare_quantities hK has hst.le htb c x
    rw [h.1, h.2.1]
    simp

/-- Equality in the forward kernel Poincare bound holds exactly for constant
smooth data on a compact connected super-Ricci background. -/
theorem conjugateKernel_forward_poincare_eq_iff [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r) :
    ProbabilityTheory.variance φ (conjugateKernelMeasure g K t x s) =
      2*(t-s)*kernelEvolution g K s
        (fun y => (g s).inner y (gradientFun (g s) φ y) (gradientFun (g s) φ y)) t x ↔
        ∃ c : ℝ, ∀ y, φ y = c := by
  constructor
  · intro he
    apply kernelHeatDissipation_weighted_zero_implies_constant hK hg has hst htb φ hφ x hSR
      (fun r => t-r) (by fun_prop) (fun r hr => sub_pos.mpr hr.2)
    have hd := conjugateKernel_forward_poincare_deficit hK hg has hst htb φ hφ x
    linarith
  · rintro ⟨c,hc⟩
    have hφeq : φ = fun _ => c := funext hc
    rw [hφeq]
    have h := constant_poincare_quantities hK has hst.le htb c x
    rw [h.1, h.2.2]
    simp

end RicciFlow.Analysis.Heat.Evolving
