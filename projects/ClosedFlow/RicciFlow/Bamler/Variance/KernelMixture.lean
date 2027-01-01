/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Variance.Centers
import RicciFlow.Analysis.Heat.Evolving.KernelMixtureComposition
import RicciFlow.Analysis.Heat.Evolving.KernelProductTransport
import RicciFlow.Analysis.Heat.Evolving.IntervalKernelMeasure

/-!
# Variance monotonicity with different terminal poles

Bamler arXiv:2008.07093v3, the source statement at lines511–513 following
Cor_conj_HK_monotone. The actual same-kernel mixture law proves monotonicity
through the min-terminal face, including one or two Dirac measures. No limit
of singular densities is used. A general arbitrary-probability mixture bound
is immediately consumed by the original-domain canonical-kernel theorem.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Bamler.Variance
open scoped Topology Manifold ContDiff ENNReal

namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem integral_product_conjugateKernelMixture
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (μ ν : ProbabilityMeasure M) (φ : M × M → ℝ) (hφ : Continuous φ) :
    (∫ p, φ p ∂(conjugateKernelMixture g K hK has hst htb μ : Measure M).prod
      (conjugateKernelMixture g K hK has hst htb ν : Measure M)) =
      ∫ p : M × M, twoPointKernelEvolution g K s φ t p.1 p.2
        ∂(μ : Measure M).prod (ν : Measure M) := by
  rcases hst.eq_or_lt with rfl | hst
  · simp only [conjugateKernelMixture_self, twoPointKernelEvolution_self]
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let μs := conjugateKernelMixture g K hK has hst.le htb μ
  let νs := conjugateKernelMixture g K hK has hst.le htb ν
  let A : M × M → ℝ := fun p => kernelEvolution g K s (fun w => φ (p.1, w)) t p.2
  let B : M × M → ℝ := fun p => twoPointKernelEvolution g K s φ t p.1 p.2
  have hA : Continuous A := hK.continuous_parameter_kernelEvolution has hst.le htb φ hφ
  have hB : Continuous B :=
    (hK.continuousOn_twoPointKernelEvolution has (hst.trans_le htb) φ hφ).comp_continuous
      (continuous_const.prodMk continuous_id) (fun p => ⟨⟨hst.le, htb⟩, mem_univ p⟩)
  have hiφ := hφ.integrable_of_hasCompactSupport
    (μ := (μs : Measure M).prod (νs : Measure M)) (HasCompactSupport.of_compactSpace _)
  have hiA := hA.integrable_of_hasCompactSupport
    (μ := (μs : Measure M).prod (ν : Measure M)) (HasCompactSupport.of_compactSpace _)
  have hiB := hB.integrable_of_hasCompactSupport
    (μ := (μ : Measure M).prod (ν : Measure M)) (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ z, ∫ w, φ (z, w) ∂(νs : Measure M) ∂(μs : Measure M) := integral_prod _ hiφ
    _ = ∫ z, ∫ y, A (z, y) ∂(ν : Measure M) ∂(μs : Measure M) := by
      apply integral_congr_ae
      filter_upwards with z
      exact hK.integral_conjugateKernelMixture_eq_heat has hst.le htb ν (fun w => φ (z, w))
        (hφ.comp (continuous_const.prodMk continuous_id))
    _ = ∫ y, ∫ z, A (z, y) ∂(μs : Measure M) ∂(ν : Measure M) := integral_integral_swap hiA
    _ = ∫ y, ∫ x, kernelEvolution g K s (fun z => A (z, y)) t x
        ∂(μ : Measure M) ∂(ν : Measure M) := by
      apply integral_congr_ae
      filter_upwards with y
      exact hK.integral_conjugateKernelMixture_eq_heat has hst.le htb μ (fun z => A (z, y))
        (hA.comp (continuous_id.prodMk continuous_const))
    _ = ∫ y, ∫ x, B (x, y) ∂(μ : Measure M) ∂(ν : Measure M) := by
      apply integral_congr_ae
      filter_upwards with y
      apply integral_congr_ae
      filter_upwards with x
      exact (hK.twoPointKernelEvolution_eq_iterated has hst.le htb φ hφ x y).symm
    _ = _ := (integral_prod_symm _ hiB).symm

variable [PreconnectedSpace M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)]

/-- The actual same-kernel mixtures of arbitrary terminal probabilities satisfy
the variance bound, with compactness supplying all finite moments. Equal-time
mixtures are the original probabilities themselves. -/
theorem IsEvolvingHeatKernel.metricVariance_mixture_bound
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ q ∈ Ioo a b, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (μ ν : ProbabilityMeasure M) :
    (riemannianMetricVariance (g s)
      (conjugateKernelMixture g K hK has hst htb μ : Measure M)
      (conjugateKernelMixture g K hK has hst htb ν : Measure M)).toReal ≤
      (riemannianMetricVariance (g t) (μ : Measure M) (ν : Measure M)).toReal +
        Hn (Module.finrank ℝ E) * (t - s) := by
  rcases hst.eq_or_lt with rfl | hst
  · simp only [conjugateKernelMixture_self, sub_self, mul_zero, add_zero, le_refl]
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let φ : M × M → ℝ := fun p => (riemannianEDistOf (g s) p.1 p.2).toReal ^ 2
  let ψ : M × M → ℝ := fun p => (riemannianEDistOf (g t) p.1 p.2).toReal ^ 2
  have hφ : Continuous φ := by
    let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
    exact (continuous_fst.dist continuous_snd).pow 2
  have hψ : Continuous ψ := by
    let : PseudoMetricSpace M := (g t).toPseudoMetricSpace
    exact (continuous_fst.dist continuous_snd).pow 2
  let u : M × M → ℝ := fun p => twoPointKernelEvolution g K s φ t p.1 p.2
  have hu : Continuous u :=
    (hK.continuousOn_twoPointKernelEvolution has (hst.trans_le htb) φ hφ).comp_continuous
      (continuous_const.prodMk continuous_id) (fun p => ⟨⟨hst.le, htb⟩, mem_univ p⟩)
  let ρ := (μ : Measure M).prod (ν : Measure M)
  let C : ℝ := Hn (Module.finrank ℝ E) * (t - s)
  have hiu := hu.integrable_of_hasCompactSupport (μ := ρ) (HasCompactSupport.of_compactSpace _)
  have hiψ := hψ.integrable_of_hasCompactSupport (μ := ρ) (HasCompactSupport.of_compactSpace _)
  have hcmp := integral_mono hiu (hiψ.add (integrable_const C))
    (fun p => hK.twoPoint_distance_sq_bound hg hSR has hst.le htb p.1 p.2)
  change (∫ p, u p ∂ρ) ≤ ∫ p, ψ p + C ∂ρ at hcmp
  rw [integral_add hiψ (integrable_const C)] at hcmp
  have hC : (∫ _ : M × M, C ∂ρ) = C := by simp [ρ]
  rw [hC] at hcmp
  rw [riemannianMetricVariance_toReal_eq_integral_prod_sq,
    riemannianMetricVariance_toReal_eq_integral_prod_sq,
    integral_product_conjugateKernelMixture hK has hst.le htb μ ν φ hφ]
  exact hcmp

/-- The source variance monotonicity for two possibly different terminal
poles, on the entire admitted original past including the min-terminal face. -/
theorem IsEvolvingHeatKernelOn.metricVariance_distinct_poles_monotoneOn
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernelOn g J K) (hJ : OrdConnected J)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
    (hSR : ∀ q ∈ interior J, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) (x₁ x₂ : M) :
    MonotoneOn (fun s =>
      (riemannianMetricVariance (g s) (conjugateKernelMeasure g K t₁ x₁ s)
        (conjugateKernelMeasure g K t₂ x₂ s)).toReal + Hn (Module.finrank ℝ E) * s)
      (J ∩ Iic (min t₁ t₂)) := by
  intro s hs t ht hst
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  have htm₁ : t ≤ t₁ := ht.2.trans (min_le_left _ _)
  have htm₂ : t ≤ t₂ := ht.2.trans (min_le_right _ _)
  have hmax : max t₁ t₂ ∈ J := by
    rcases le_total t₁ t₂ with h | h
    · simpa only [max_eq_right h] using ht₂
    · simpa only [max_eq_left h] using ht₁
  have hsub := hJ.out hs.1 hmax
  have hk := hK s (max t₁ t₂) (hst.trans_le (htm₁.trans (le_max_left _ _))) hsub
  let μ := conjugateKernelProbability g K hk hst.le htm₁ (le_max_left _ _) x₁
  let ν := conjugateKernelProbability g K hk hst.le htm₂ (le_max_right _ _) x₂
  have hb := hk.metricVariance_mixture_bound
    (metricFamilyLocallySmoothOn_of_locallySmoothOn hg hsub)
    (fun q hq => hSR q (mem_interior.mpr
      ⟨Ioo _ _, Ioo_subset_Icc_self.trans hsub, isOpen_Ioo, hq⟩))
    le_rfl hst.le (htm₁.trans (le_max_left _ _)) μ ν
  have he₁ := hk.conjugateKernelMixture_conjugate le_rfl hst.le htm₁ (le_max_left _ _) x₁
  have he₂ := hk.conjugateKernelMixture_conjugate le_rfl hst.le htm₂ (le_max_right _ _) x₂
  change conjugateKernelMixture g K hk le_rfl hst.le
    (htm₁.trans (le_max_left _ _)) μ = _ at he₁
  change conjugateKernelMixture g K hk le_rfl hst.le
    (htm₁.trans (le_max_left _ _)) ν = _ at he₂
  rw [he₁, he₂] at hb
  change (riemannianMetricVariance (g s) (conjugateKernelMeasure g K t₁ x₁ s)
    (conjugateKernelMeasure g K t₂ x₂ s)).toReal ≤
    (riemannianMetricVariance (g t) (conjugateKernelMeasure g K t₁ x₁ t)
      (conjugateKernelMeasure g K t₂ x₂ t)).toReal + Hn (Module.finrank ℝ E) * (t - s) at hb
  linarith only [hb]

end RicciFlow.Analysis.Heat.Evolving

namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Raw original-domain super-Ricci geometry constructs ONE canonical kernel
before all terminal poles and comparison times in the source statement. -/
theorem intervalHeatKernel_metricVariance_distinct_poles_monotoneOn
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : OrdConnected J)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
    (hSR : ∀ q ∈ interior J, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q) :
    let K := intervalHeatKernel g hJ hg
    ∀ t₁ ∈ J, ∀ t₂ ∈ J, ∀ x₁ x₂ : M,
      MonotoneOn (fun s =>
        (riemannianMetricVariance (g s) (conjugateKernelMeasure g K t₁ x₁ s)
          (conjugateKernelMeasure g K t₂ x₂ s)).toReal + Hn (Module.finrank ℝ E) * s)
        (J ∩ Iic (min t₁ t₂)) := by
  intro K t₁ ht₁ t₂ ht₂ x₁ x₂
  have hK := isEvolvingHeatKernelOn_intervalHeatKernel g hJ hg
  exact hK.metricVariance_distinct_poles_monotoneOn hJ hg hSR ht₁ ht₂ x₁ x₂

end RicciFlow.Analysis.Heat.Evolving
