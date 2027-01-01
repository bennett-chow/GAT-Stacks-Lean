/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedEnergyBounds
import RicciFlow.Bamler.Entropy.NashComparison

/-!
# Nash basepoint bounds on an actual Ricci flow

The Ricci equation and the proved pointed energy bound discharge the auxiliary
inputs of the general Nash estimates. The gradient estimate is Bamler I,
arXiv:2008.07093v3, `Thm_NN_dependence`. The comparison theorem below uses a
scalar lower bound at the original reference time `s`; this differs from the
intermediate-time hypothesis printed in `Cor_NN_variation`.

All estimates use the same kernel. Spatial estimates and comparison allow
the terminal time, including equal-time Dirac transitions in the comparison.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] in
private theorem ricci_metric_derivative_lower
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t r : ℝ} (hflow : Ioo a b ⊆ D.regular)
    (has : a ≤ s) (htb : t ≤ b) (hr : r ∈ Ioo s t)
    (x : M) (v : TangentSpace I x) :
    -2 * ricciTensor (S.family.metric r) x v v ≤
      deriv (fun q => (S.family.metric q).inner x v v) r := by
  have h := metricDerivAt S hS ⟨r, hflow ⟨has.trans_lt hr.1, hr.2.trans_le htb⟩⟩ x v v
  change HasDerivAt _ (-2 * metricRicciAt (S.family.metric r) x (vec2 v v)) r at h
  simpa only [metricRicciAt_apply_eq_ricciTensor] using h.deriv.ge

/-- The squared Nash gradient bound, with target energy derived from Ricci flow. -/
theorem pointedNashEntropy_gradient_sq_le
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (x : M) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y) :
    (S.family.metric t).inner x
      (gradientFun (S.family.metric t) (pointedNashEntropy S.family.metric K s t) x)
      (gradientFun (S.family.metric t) (pointedNashEntropy S.family.metric K s t) x) ≤
        (Module.finrank ℝ E : ℝ) / (2 * (t - s)) - Rmin :=
  pointedNashEntropy_gradient_sq_le_of_target_energy hK has hst htb hg
    (fun _ hr => ricci_metric_derivative_lower S hS hflow has htb hr) x Rmin hR
    (kernelPotential_target_energy_le S hS hK hg has hst htb
      (fun _ hr => hflow ⟨hr.1, hr.2.trans_le htb⟩)
      (fun _ hr => hcarrier ⟨hr.1, hr.2.trans htb⟩) hn x)

/-- The actual later metric gives the Nash Lipschitz bound, also when its constant is zero. -/
theorem pointedNashEntropy_lipschitz [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y) :
    letI := (S.family.metric t).toPseudoMetricSpace
    LipschitzWith
      ⟨Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (t - s)) - Rmin), Real.sqrt_nonneg _⟩
      (pointedNashEntropy S.family.metric K s t) :=
  pointedNashEntropy_lipschitz_of_target_energy hK has hg hst htb
    (fun _ hr => ricci_metric_derivative_lower S hS hflow has htb hr) Rmin hR
    (fun x => kernelPotential_target_energy_le S hS hK hg has hst htb
      (fun _ hr => hflow ⟨hr.1, hr.2.trans_le htb⟩)
      (fun _ hr => hcarrier ⟨hr.1, hr.2.trans htb⟩) hn x)

/-- Common-slice comparison on Ricci flow, with the scalar bound at the original
entropy reference `s`. The logarithm retains the ordered second pole `t₂`. -/
theorem pointedNashEntropy_comparison [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t₁ t₂ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt₁ : r ≤ t₁) (hrt₂ : r ≤ t₂)
    (ht₁b : t₁ ≤ b) (ht₂b : t₂ ≤ b) (hn : 0 < Module.finrank ℝ E)
    (Rmin : ℝ) (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    (x₁ x₂ : M) :
    letI := (S.family.metric r).toPseudoMetricSpace
    pointedNashEntropy S.family.metric K s t₁ x₁ -
      pointedNashEntropy S.family.metric K s t₂ x₂ ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin) *
        (ProbabilityMeasure.wassersteinOne
          (conjugateKernelProbability S.family.metric K hK
            (has.trans hsr.le) hrt₁ ht₁b x₁)
          (conjugateKernelProbability S.family.metric K hK
            (has.trans hsr.le) hrt₂ ht₂b x₂)).toReal +
      (Module.finrank ℝ E : ℝ) / 2 * Real.log ((t₂ - s) / (r - s)) :=
  pointedNashEntropy_comparison_of_target_energy hK has hg hsr hrt₁ hrt₂ ht₁b ht₂b
    (fun _ hr => ricci_metric_derivative_lower S hS hflow has le_rfl hr) Rmin hR
    (fun x => kernelPotential_target_energy_le S hS hK hg has hsr (hrt₁.trans ht₁b)
      (fun _ hr => hflow ⟨hr.1, hr.2.trans_le (hrt₁.trans ht₁b)⟩)
      (fun _ hr => hcarrier ⟨hr.1, hr.2.trans (hrt₁.trans ht₁b)⟩) hn x) x₁ x₂

end RicciFlow.Bamler.Entropy
