/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashRicci
import RicciFlow.Analysis.Heat.Evolving.IntervalKernelMeasure
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution

/-!
# Nash spatial estimates on the original Ricci-flow time domain

Actual Ricci geometry supplies the closed-slab solution and smoothness data.
The same original kernel defines entropy, potential and transition measures.
Spatial and integral estimates include both physical time faces.

The source is Bamler I, arXiv:2008.07093v3, the spatial part of Theorem 5.9
and Proposition 5.13. The common-slice comparison is the user-approved
Corollary 5.11 correction: the scalar bound is imposed at the original
reference s, while the Wasserstein metric is at the common slice r.
The ordered logarithm uses the second pole t₂. Dirac cases are included.
No terminal ordinary heat-operator derivative is asserted here.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual squared Nash gradient bound includes the original terminal face,
with no auxiliary energy or analytic solution hypothesis. -/
theorem pointedNashEntropy_gradient_sq_le_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {s t : ℝ} (hst : s < t) (hwindow : Icc s t ⊆ J)
    (hn : 0 < Module.finrank ℝ E) (x : M) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (g s) y) :
    (g t).inner x
      (gradientFun (g t) (pointedNashEntropy g K s t) x)
      (gradientFun (g t) (pointedNashEntropy g K s t) x) ≤
        (Module.finrank ℝ E : ℝ) / (2 * (t - s)) - Rmin := by
  let D := RealTimeInterval.closed s t hst.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hrestricted : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier :=
    hflow.mono hwindow
  have hS : IsSolutionOn S :=
    hrestricted.isSolutionOn_of_ordConnected ordConnected_Icc hst (fun _ h => h)
  have hg : MetricFamilyLocallySmoothOn g s t :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hwindow
  have hk : IsEvolvingHeatKernel g s t K := hK s t hst hwindow
  exact pointedNashEntropy_gradient_sq_le S hS hk hg
    (fun _ h => h) (fun _ h => h) le_rfl hst le_rfl hn x Rmin hR

/-- The spatial norm inequality displayed in Theorem 5.9, for the same
original kernel and actual terminal metric. -/
theorem pointedNashEntropy_gradient_le_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {s t : ℝ} (hst : s < t) (hwindow : Icc s t ⊆ J)
    (hn : 0 < Module.finrank ℝ E) (x : M) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (g s) y) :
    Real.sqrt ((g t).inner x
      (gradientFun (g t) (pointedNashEntropy g K s t) x)
      (gradientFun (g t) (pointedNashEntropy g K s t) x)) ≤
        Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (t - s)) - Rmin) :=
  Real.sqrt_le_sqrt
    (pointedNashEntropy_gradient_sq_le_on hflow hK hst hwindow hn x Rmin hR)

/-- The terminal-metric Lipschitz estimate needs no strict positivity of its
coefficient and makes no division by that coefficient. -/
theorem pointedNashEntropy_lipschitz_on [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {s t : ℝ} (hst : s < t) (hwindow : Icc s t ⊆ J)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (g s) y) :
    letI := (g t).toPseudoMetricSpace
    LipschitzWith
      ⟨Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (t - s)) - Rmin), Real.sqrt_nonneg _⟩
      (pointedNashEntropy g K s t) := by
  let D := RealTimeInterval.closed s t hst.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hrestricted : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier :=
    hflow.mono hwindow
  have hS : IsSolutionOn S :=
    hrestricted.isSolutionOn_of_ordConnected ordConnected_Icc hst (fun _ h => h)
  have hg : MetricFamilyLocallySmoothOn g s t :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hwindow
  have hk : IsEvolvingHeatKernel g s t K := hK s t hst hwindow
  exact pointedNashEntropy_lipschitz S hS hk hg
    (fun _ h => h) (fun _ h => h) le_rfl hst le_rfl hn Rmin hR

/-- The corrected common-slice comparison retains the original reference s,
scalar bound at s, actual g(r) Wasserstein distance, and the ordered t₂ loss.
Both r=t₁ and r=t₂ are allowed, with the corresponding actual Dirac measure. -/
theorem pointedNashEntropy_comparison_on [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) (hJ : OrdConnected J)
    {s r t₁ t₂ : ℝ} (hs : s ∈ J) (hr : r ∈ J)
    (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J)
    (hsr : s < r) (hrt₁ : r ≤ t₁) (hrt₂ : r ≤ t₂)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (g s) y) (x₁ x₂ : M) :
    letI := (g r).toPseudoMetricSpace
    pointedNashEntropy g K s t₁ x₁ - pointedNashEntropy g K s t₂ x₂ ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin) *
        (ProbabilityMeasure.wassersteinOne
          (conjugateKernelProbabilityOn g K hK hJ hr ht₁ hrt₁ x₁)
          (conjugateKernelProbabilityOn g K hK hJ hr ht₂ hrt₂ x₂)).toReal +
      (Module.finrank ℝ E : ℝ) / 2 * Real.log ((t₂ - s) / (r - s)) := by
  have htop : max t₁ t₂ ∈ J := by
    rcases le_total t₁ t₂ with h | h
    · simpa only [max_eq_right h] using ht₂
    · simpa only [max_eq_left h] using ht₁
  have hgap : s < max t₁ t₂ := hsr.trans_le (hrt₁.trans (le_max_left _ _))
  have hwindow : Icc s (max t₁ t₂) ⊆ J := hJ.out hs htop
  let D := RealTimeInterval.closed s (max t₁ t₂) hgap.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hrestricted : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier :=
    hflow.mono hwindow
  have hS : IsSolutionOn S :=
    hrestricted.isSolutionOn_of_ordConnected ordConnected_Icc hgap (fun _ h => h)
  have hg : MetricFamilyLocallySmoothOn g s (max t₁ t₂) :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hwindow
  have hk : IsEvolvingHeatKernel g s (max t₁ t₂) K := hK s (max t₁ t₂) hgap hwindow
  exact pointedNashEntropy_comparison S hS hk hg (fun _ h => h) (fun _ h => h)
    le_rfl hsr hrt₁ hrt₂ (le_max_left _ _) (le_max_right _ _) hn Rmin hR x₁ x₂

/-- The actual potential-energy integral is bounded by n/2 without any
scalar lower bound. Its measure uses the same kernel and original source volume. -/
theorem kernelPotential_energy_le_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {s t : ℝ} (hst : s < t) (hwindow : Icc s t ⊆ J)
    (hn : 0 < Module.finrank ℝ E) (x : M) :
    (∫ y, (t - s) * ((g s).inner y
      (gradientFun (g s) (kernelPotential g K s t x) y)
      (gradientFun (g s) (kernelPotential g K s t x) y) +
      metricScalarAt (g s) y) ∂conjugateKernelMeasure g K t x s) ≤
        (Module.finrank ℝ E : ℝ) / 2 := by
  let D := RealTimeInterval.closed s t hst.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hrestricted : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier :=
    hflow.mono hwindow
  have hS : IsSolutionOn S :=
    hrestricted.isSolutionOn_of_ordConnected ordConnected_Icc hst (fun _ h => h)
  have hg : MetricFamilyLocallySmoothOn g s t :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hwindow
  have hk : IsEvolvingHeatKernel g s t K := hK s t hst hwindow
  rw [integral_const_mul]
  exact kernelPotential_target_energy_le S hS hk hg le_rfl hst le_rfl
    (fun _ h => h) (fun _ h => h) hn x

/-- The centered-potential square is the second displayed integral in
Proposition 5.13, centered by this same original kernel's Nash entropy. -/
theorem kernelPotential_centered_square_le_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {s t : ℝ} (hst : s < t) (hwindow : Icc s t ⊆ J)
    (hn : 0 < Module.finrank ℝ E) (x : M) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (g s) y) :
    (∫ y, (kernelPotential g K s t x y - pointedNashEntropy g K s t x -
      (Module.finrank ℝ E : ℝ) / 2) ^ 2 ∂conjugateKernelMeasure g K t x s) ≤
        (Module.finrank ℝ E : ℝ) - 2 * (t - s) * Rmin := by
  let D := RealTimeInterval.closed s t hst.le
  let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
  have hrestricted : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier :=
    hflow.mono hwindow
  have hS : IsSolutionOn S :=
    hrestricted.isSolutionOn_of_ordConnected ordConnected_Icc hst (fun _ h => h)
  have hg : MetricFamilyLocallySmoothOn g s t :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hwindow
  have hk : IsEvolvingHeatKernel g s t K := hK s t hst hwindow
  have hv := kernelPotential_variance_le S hS hk hg le_rfl hst le_rfl
    (fun _ h => h) (fun _ h => h) hn x Rmin hR
  change ProbabilityTheory.variance (kernelPotential g K s t x)
    (conjugateKernelMeasure g K t x s) ≤
      (Module.finrank ℝ E : ℝ) - 2 * (t - s) * Rmin at hv
  rw [ProbabilityTheory.variance_eq_integral
    (kernelPotential_contMDiff hk le_rfl hst le_rfl x).continuous.aemeasurable] at hv
  calc
    _ = ∫ y, (kernelPotential g K s t x y -
        ∫ z, kernelPotential g K s t x z ∂conjugateKernelMeasure g K t x s) ^ 2
          ∂conjugateKernelMeasure g K t x s := by
      apply integral_congr_ae
      filter_upwards with y
      rw [pointedNashEntropy_eq_integral_potential hk le_rfl hst le_rfl x]
      ring
    _ ≤ _ := hv

end RicciFlow.Bamler.Entropy
