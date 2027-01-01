/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.EnergyInterpolation
import RicciFlow.Analysis.Heat.Evolving.InformationComparison
/-!
# InformationDissipation

Actual signed information dissipation and original closed endpoints.
The same supplied canonical K,hK remains explicit; existence is separate.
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

/-- Actual signed logarithmic dissipation, with one-sided metric derivatives
on the physical closed slab. -/
def heatInformationDissipation (g : ℝ → SmoothRiemannianMetric I M)
    (s t : ℝ) (u : ℝ → M → ℝ) (r : ℝ) (y : M) : ℝ :=
  u r y * heatBochnerDissipation g s t (fun q z => Real.log (u q z)) r y

/-- Logarithmic dissipation observed through the same supplied evolving kernel. -/
def kernelInformationDissipation (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (φ : M → ℝ) (x : M) (r : ℝ) : ℝ :=
  kernelEvolution g K r (heatInformationDissipation g s t (kernelEvolution g K s φ) r) t x

omit [I.Boundaryless] in
/-- Strict positive continuous data remain positive also at elapsed time zero. -/
theorem IsEvolvingHeatKernel.kernelEvolution_pos_of_pos
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) (hφpos : ∀ y, 0 < φ y) (x : M) :
    0 < kernelEvolution g K s φ t x := by
  rcases hst.eq_or_lt with he | he
  · subst t
    simpa only [kernelEvolution_self] using hφpos x
  · apply hK.kernelEvolution_pos has he htb φ hφ (fun y => (hφpos y).le) _ x
    intro hz
    have hp := hφpos x
    simp only [hz, Pi.zero_apply, lt_self_iff_false] at hp

/-- Actual information has the exact signed logarithmic Bochner derivative.
Continuous nonnegative nonzero data suffice at strictly positive elapsed time. -/
theorem kernelHeatInformation_hasDerivAt
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (htb : t ≤ b) (hr : r ∈ Ioo s t)
    (φ : M → ℝ) (hφ : Continuous φ) (hφ₀ : ∀ y, 0 ≤ φ y) (hne : φ ≠ 0) (x : M) :
    HasDerivAt (kernelHeatInformation g K s t φ x)
      (-kernelInformationDissipation g K s t φ x r) r := by
  have hs : s ∈ Ico a b := ⟨has, (hr.1.trans hr.2).trans_le htb⟩
  let u := kernelEvolution g K s φ
  have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Ioo s t ×ˢ univ) :=
    (hK.smoothPositiveTimeData s hs φ hφ).mono
      (fun z hz => ⟨⟨hz.1.1, hz.1.2.le.trans htb⟩, hz.2⟩)
  have hp (q : ℝ) (hq : q ∈ Ioo s t) (y : M) : 0 < u q y :=
    hK.kernelEvolution_pos has hq.1 (hq.2.le.trans htb) φ hφ hφ₀ hne y
  have hG := (gradSq_joint g isOpen_Ioo
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g (Icc a b) hg.contMDiffOn α i j).mono
      (fun z hz => ⟨⟨has.trans hz.1.1.le, hz.1.2.le.trans htb⟩, hz.2⟩)) u hu).div₀ hu
        (fun p hp' => (hp p.1 hp'.1 p.2).ne')
  have hh := kernelEvolution_moving_hasDerivAt hK hg has htb hr
    (fun z y => (g z).inner y (gradientFun (g z) (u z) y)
      (gradientFun (g z) (u z) y) / u z y) hG x
  change HasDerivAt (kernelHeatInformation g K s t φ x) _ r at hh
  apply hh.congr_deriv
  have he (y : M) :
      deriv (fun z => (g z).inner y (gradientFun (g z) (u z) y)
        (gradientFun (g z) (u z) y) / u z y) r -
        laplacian (LeviCivita (g r)) (g r)
          (fun z => (g r).inner z (gradientFun (g r) (u r) z)
            (gradientFun (g r) (u r) z) / u r z) y =
        -heatInformationDissipation g s t u r y := by
    rw [heat_information_density_evolution hg has htb u hu hp hr
      (fun y => (hK.solvesContinuousData s hs φ hφ).equation r ⟨hr.1, hr.2.trans_le htb⟩ y)]
    unfold heatInformationDissipation heatBochnerDissipation
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
    ring
  simp_rw [he]
  simp only [kernelInformationDissipation, kernelEvolution, ite_eq_right hr.2.ne']
  rw [← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => mul_neg _ _)

/-- For positive smooth data, actual information is continuous at both physical endpoints. -/
theorem kernelHeatInformation_continuousOn
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφpos : ∀ y, 0 < φ y) (x : M) :
    ContinuousOn (kernelHeatInformation g K s t φ x) (Icc s t) := by
  have hu := (hK.smoothInitial s ⟨has, hst.trans_le htb⟩ φ hφ).mono
    (fun p (hp : p ∈ Icc s t ×ˢ univ) => ⟨⟨hp.1.1,hp.1.2.trans htb⟩,hp.2⟩)
  have hG := (gradient_norm_sq_continuousOn_family g
    (hg.contMDiffOn.mono (fun p hp => ⟨⟨has.trans hp.1.1,hp.1.2.trans htb⟩,hp.2⟩)) _ hu).div
      hu.continuousOn (fun p hp =>
        (hK.kernelEvolution_pos_of_pos has hp.1.1 (hp.1.2.trans htb) φ hφ.continuous hφpos p.2).ne')
  have h := hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x (J := Icc s t)
    (fun r hr => ⟨has.trans hr.1,hr.2⟩)
    (fun r y => (g r).inner y (gradientFun (g r) (kernelEvolution g K s φ r) y)
      (gradientFun (g r) (kernelEvolution g K s φ r) y) / kernelEvolution g K s φ r y) hG
  apply h.congr
  intro r hr
  exact hK.kernelEvolution_eq_integral (has.trans hr.1) hr.2 htb x _

/-- The complete actual logarithmic Bochner density is jointly smooth on the
original closed slab for positive smooth initial data. -/
theorem heatInformationDissipation_contMDiffOn
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφpos : ∀ y, 0 < φ y) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (heatInformationDissipation g s t (kernelEvolution g K s φ)))
        (Icc s t ×ˢ univ) := by
  have hu := (hK.smoothInitial s ⟨has,hst.trans_le htb⟩ φ hφ).mono
    (fun p (hp : p ∈ Icc s t ×ˢ univ) => ⟨⟨hp.1.1,hp.1.2.trans htb⟩,hp.2⟩)
  exact hu.mul (heatBochnerDissipation_contMDiffOn g hst
    (hg.contMDiffOn.mono (fun p hp => ⟨⟨has.trans hp.1.1,hp.1.2.trans htb⟩,hp.2⟩))
    (hu.log (fun p hp =>
      (hK.kernelEvolution_pos_of_pos has hp.1.1 (hp.1.2.trans htb) φ hφ.continuous hφpos p.2).ne')))

/-- The same-kernel observed logarithmic dissipation is continuous through both endpoints. -/
theorem kernelInformationDissipation_continuousOn
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφpos : ∀ y, 0 < φ y) (x : M) :
    ContinuousOn (kernelInformationDissipation g K s t φ x) (Icc s t) := by
  have h := hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x (J := Icc s t)
    (fun r hr => ⟨has.trans hr.1,hr.2⟩) _
    (heatInformationDissipation_contMDiffOn hK hg has hst htb φ hφ hφpos).continuousOn
  apply h.congr
  intro r hr
  exact hK.kernelEvolution_eq_integral (has.trans hr.1) hr.2 htb x _
end RicciFlow.Analysis.Heat.Evolving
