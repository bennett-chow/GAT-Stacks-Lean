/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.BochnerDissipation
import RicciFlow.Analysis.Heat.Evolving.Semigroup
import RicciFlow.Analysis.Heat.Evolving.GradientComparison

/-!
# Exact conditional heat-energy interpolation

The same supplied evolving kernel appears in A and D. Endpoint values use the
identity evolution, and endpoint metric derivatives are within the original slab.
No curvature sign is assumed in the identity.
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
/-- Dissipation observed through the same supplied evolving kernel. -/
def kernelHeatDissipation (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (φ : M → ℝ) (x : M) (r : ℝ) : ℝ :=
  kernelEvolution g K r (heatBochnerDissipation g s t (kernelEvolution g K s φ) r) t x

/-- Terminal dissipation uses actual point evaluation. -/
theorem kernelHeatDissipation_terminal (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (φ : M → ℝ) (x : M) :
    kernelHeatDissipation g K s t φ x t = heatBochnerDissipation g s t (kernelEvolution g K s φ) t x
      := by
  exact kernelEvolution_self g K t _ x

/-- Exact signed derivative of observed heat energy, without a curvature sign.
Continuous initial data suffice at every strictly intermediate time. -/
theorem kernelHeatEnergy_hasDerivAt
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (htb : t ≤ b) (hr : r ∈ Ioo s t)
    (φ : M → ℝ) (hφ : Continuous φ) (x : M) :
    HasDerivAt (kernelHeatEnergy g K s t φ x) (-kernelHeatDissipation g K s t φ x r) r := by
  have hs : s ∈ Ico a b := ⟨has, (hr.1.trans hr.2).trans_le htb⟩
  let u := kernelEvolution g K s φ
  have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Ioo s t ×ˢ univ) :=
    (hK.smoothPositiveTimeData s hs φ hφ).mono
      (fun z hz => ⟨⟨hz.1.1, hz.1.2.le.trans htb⟩, hz.2⟩)
  have hG := gradSq_joint g isOpen_Ioo
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g (Icc a b) hg.contMDiffOn α i j).mono
      (fun z hz => ⟨⟨has.trans hz.1.1.le, hz.1.2.le.trans htb⟩, hz.2⟩)) u hu
  have hh := kernelEvolution_moving_hasDerivAt hK hg has htb hr
    (fun z y => (g z).inner y (gradientFun (g z) (u z) y) (gradientFun (g z) (u z) y)) hG x
  change HasDerivAt (kernelHeatEnergy g K s t φ x) _ r at hh
  apply hh.congr_deriv
  have he (y : M) :
      deriv (fun z => (g z).inner y (gradientFun (g z) (u z) y)
        (gradientFun (g z) (u z) y)) r -
        laplacian (LeviCivita (g r)) (g r)
          (fun z => (g r).inner z (gradientFun (g r) (u r) z) (gradientFun (g r) (u r) z)) y =
        -heatBochnerDissipation g s t u r y := by
    rw [heat_gradient_sq_evolution hg has htb u hu hr
      (fun y => (hK.solvesContinuousData s hs φ hφ).equation r ⟨hr.1, hr.2.trans_le htb⟩ y)]
    unfold heatBochnerDissipation
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
    ring
  simp_rw [he]
  simp only [kernelHeatDissipation, kernelEvolution, ite_eq_right hr.2.ne']
  rw [← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => mul_neg _ _)

/-- Actual nonnegative metric defect makes the actual observed dissipation
nonnegative, including the two physical endpoints. -/
theorem kernelHeatDissipation_nonneg
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (htb : t ≤ b) (hr : r ∈ Icc s t)
    (φ : M → ℝ) (x : M)
    (hSR : ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ derivWithin (fun q => (g q).inner y V V) (Icc s t) r) :
    0 ≤ kernelHeatDissipation g K s t φ x r := by
  unfold kernelHeatDissipation
  rw [hK.kernelEvolution_eq_integral (has.trans hr.1) hr.2 htb]
  apply integral_nonneg
  intro y
  change 0 ≤ heatBochnerDissipation g s t (kernelEvolution g K s φ) r y
  unfold heatBochnerDissipation
  have hn := normSq0S_nonneg (g r) y 2 (hessTensorAt (g r) (kernelEvolution g K s φ r) y)
  have hb := hSR y (gradientFun (g r) (kernelEvolution g K s φ r) y)
  linarith

/-- The exact signed energy identity once integrability of the actual displayed
Bochner density has been established. This is an FTC receiving lemma; it is
completed below by the closed-endpoint regularity producer. -/
theorem kernelHeatEnergy_sub_eq_integral_dissipation_of_intervalIntegrable
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r₁ r₂ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M)
    (hsr : s ≤ r₁) (hrr : r₁ ≤ r₂) (hrt : r₂ ≤ t)
    (hD : IntervalIntegrable (kernelHeatDissipation g K s t φ x) volume r₁ r₂) :
    kernelHeatEnergy g K s t φ x r₁ - kernelHeatEnergy g K s t φ x r₂ =
      ∫ r in r₁..r₂, kernelHeatDissipation g K s t φ x r := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrr
    ((kernelHeatEnergy_continuousOn hK hg has hst htb φ hφ x).mono
      (fun r hr => ⟨hsr.trans hr.1, hr.2.trans hrt⟩))
    (fun r hr => kernelHeatEnergy_hasDerivAt hK hg has htb
      ⟨hsr.trans_lt hr.1, hr.2.trans_le hrt⟩ φ hφ.continuous x) hD.neg
  rw [intervalIntegral.integral_neg] at hh
  linarith
/-- The actual kernel-observed Bochner density is continuous on the full original
closed interval, without a curvature sign or a time extension. -/
theorem kernelHeatDissipation_continuousOn
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M) :
    ContinuousOn (kernelHeatDissipation g K s t φ x) (Icc s t) := by
  have hD := heatBochnerDissipation_contMDiffOn g hst
    (hg.contMDiffOn.mono (fun p hp => ⟨⟨has.trans hp.1.1, hp.1.2.trans htb⟩, hp.2⟩))
    ((hK.smoothInitial s ⟨has, hst.trans_le htb⟩ φ hφ).mono
      (fun p hp => ⟨⟨hp.1.1, hp.1.2.trans htb⟩, hp.2⟩))
  have h := hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x (J := Icc s t)
    (fun r hr => ⟨has.trans hr.1, hr.2⟩)
    (heatBochnerDissipation g s t (kernelEvolution g K s φ)) hD.continuousOn
  apply h.congr
  intro r hr
  exact hK.kernelEvolution_eq_integral (has.trans hr.1) hr.2 htb x _

/-- Exact heat-energy interpolation, including either endpoint and a zero-length
subinterval. The dissipation is the actual displayed signed Bochner density. -/
theorem kernelHeatEnergy_sub_eq_integral_dissipation
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r₁ r₂ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M)
    (hsr : s ≤ r₁) (hrr : r₁ ≤ r₂) (hrt : r₂ ≤ t) :
    kernelHeatEnergy g K s t φ x r₁ - kernelHeatEnergy g K s t φ x r₂ =
      ∫ r in r₁..r₂, kernelHeatDissipation g K s t φ x r := by
  apply kernelHeatEnergy_sub_eq_integral_dissipation_of_intervalIntegrable
    hK hg has hst htb φ hφ x hsr hrr hrt
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hrr]
  exact (kernelHeatDissipation_continuousOn hK hg has hst htb φ hφ x).mono
    (fun r hr => ⟨hsr.trans hr.1, hr.2.trans hrt⟩)

/-- The gradient-contraction deficit equals the complete signed accumulated
Bochner dissipation, using the same kernel at every occurrence. -/
theorem kernelEvolution_gradient_deficit
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M) :
    kernelEvolution g K s
      (fun y => (g s).inner y (gradientFun (g s) φ y) (gradientFun (g s) φ y)) t x -
        (g t).inner x (gradientFun (g t) (kernelEvolution g K s φ t) x)
          (gradientFun (g t) (kernelEvolution g K s φ t) x) =
      ∫ r in s..t, kernelHeatDissipation g K s t φ x r := by
  simpa only [kernelHeatEnergy_initial, kernelHeatEnergy_terminal] using
    kernelHeatEnergy_sub_eq_integral_dissipation hK hg has hst htb φ hφ x
      (le_refl s) hst.le (le_refl t)
end RicciFlow.Analysis.Heat.Evolving
