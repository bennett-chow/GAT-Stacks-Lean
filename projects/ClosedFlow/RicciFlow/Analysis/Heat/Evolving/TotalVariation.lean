/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.SetProbability
import RicciFlow.Bamler.Score.Moments
import RicciFlow.Geometry.Metric.GaussianOscillation
import RicciFlow.MeasureTheory.ProbabilityMeasure.TotalVariation
/-!
# Sharp total variation between actual conjugate kernel columns

Conditional on the same supplied kernel and the super Ricci inequality,
the canonical probability total variation satisfies the Gaussian profile.
Null and full-volume sets are handled before applying the open-interval quantile.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold MeasureTheory ProbabilityTheory
open scoped ContDiff Topology Manifold ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Sharp all-measurable-set bound, including null and full-volume sets. -/
theorem abs_conjugateKernelMeasure_sub_le_gaussian
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (z : M) (V : TangentSpace I z),
      -2 * ricciTensor (g r) z V V ≤ deriv (fun q => (g q).inner z V V) r)
    {A : Set M} (hA : MeasurableSet A) (x y : M) :
    |(conjugateKernelMeasure g K t x s).real A -
        (conjugateKernelMeasure g K t y s).real A| ≤
      2*cdf (gaussianReal 0 1)
        ((riemannianEDistOf (g t) x y).toReal/(2*Real.sqrt (2*(t-s))))-1 := by
  let (z : M) : IsProbabilityMeasure (conjugateKernelMeasure g K t z s) :=
    hK.isProbabilityMeasure_conjugate has hst.le htb z
  have hd : 0 < Real.sqrt (2*(t-s)) := Real.sqrt_pos.mpr (by linarith)
  have hnonneg : 0 ≤ 2*cdf (gaussianReal 0 1)
      ((riemannianEDistOf (g t) x y).toReal/(2*Real.sqrt (2*(t-s))))-1 := by
    have hm := (strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
      (show 0 ≤ (riemannianEDistOf (g t) x y).toReal/(2*Real.sqrt (2*(t-s))) by positivity)
    rw [cdf_gaussianReal_zero_zero one_ne_zero] at hm
    linarith
  by_cases hz : sliceVolume g s A = 0
  · have he (z : M) : (conjugateKernelMeasure g K t z s).real A = 0 :=
      (measureReal_eq_zero_iff).mpr
        ((conjugateKernelMeasure_apply_eq_zero_iff hK has hst htb z A).mpr hz)
    simpa only [he,sub_self,abs_zero] using hnonneg
  by_cases hc : sliceVolume g s Aᶜ = 0
  · have he (z : M) : (conjugateKernelMeasure g K t z s).real A = 1 := by
      have hh := measureReal_add_measureReal_compl (μ := conjugateKernelMeasure g K t z s) hA
      have h0 : (conjugateKernelMeasure g K t z s).real Aᶜ = 0 :=
        (measureReal_eq_zero_iff).mpr
          ((conjugateKernelMeasure_apply_eq_zero_iff hK has hst htb z Aᶜ).mpr hc)
      simpa only [h0,probReal_univ,add_zero] using hh
    simpa only [he,sub_self,abs_zero] using hnonneg
  have h := DifferentialGeometry.Geometry.abs_sub_le_gaussian_profile_of_differential_bound
    (g t) (one_div_pos.mpr hd)
    ((conjugateKernelMeasure_real_contMDiff hK has hst htb hA).of_le (by simp))
    (fun z => conjugateKernelMeasure_real_mem_Ioo_of_volume hK has hst htb z hA hz hc)
    (fun z v => by
      have he : mvfderiv I (fun w => (conjugateKernelMeasure g K t w s).real A) z v =
          ∫ w in A, kernelScore K t s z v w ∂conjugateKernelMeasure g K t z s :=
        conjugateKernelMeasure_real_mfderiv hK has hst htb hA z v
      rw [he]
      simpa only [one_div,div_eq_mul_inv,one_mul] using
        abs_integral_kernelScore_set_le hK hg has hst htb hSR z v hA) x y
  convert h using 2
  congr 2
  ring

/-- Conditional EntropyRevision cor:kernel-total-variation, from Bamler arXiv:2008.07093v3
Theorem4.1. -/
theorem conjugateKernelProbability_totalVariation_le_gaussian
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (z : M) (V : TangentSpace I z),
      -2 * ricciTensor (g r) z V V ≤ deriv (fun q => (g q).inner z V V) r)
    (x y : M) :
    ProbabilityMeasure.totalVariationDist
      (conjugateKernelProbability g K hK has hst.le htb x)
      (conjugateKernelProbability g K hK has hst.le htb y) ≤
      2*cdf (gaussianReal 0 1)
        ((riemannianEDistOf (g t) x y).toReal/(2*Real.sqrt (2*(t-s))))-1 := by
  apply (ProbabilityMeasure.totalVariationDist_le_iff _ _ _).mpr
  intro A hA
  exact abs_conjugateKernelMeasure_sub_le_gaussian hK hg has hst htb hSR hA x y
/-- The conditional sharp linear bound for the canonical probability total variation. -/
theorem conjugateKernelProbability_totalVariation_le_linear
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hSR : ∀ r ∈ Ioo s t, ∀ (z : M) (V : TangentSpace I z),
      -2 * ricciTensor (g r) z V V ≤ deriv (fun q => (g q).inner z V V) r)
    (x y : M) :
    ProbabilityMeasure.totalVariationDist
      (conjugateKernelProbability g K hK has hst.le htb x)
      (conjugateKernelProbability g K hK has hst.le htb y) ≤
      (riemannianEDistOf (g t) x y).toReal/(2*Real.sqrt (Real.pi*(t-s))) := by
  exact (conjugateKernelProbability_totalVariation_le_gaussian hK hg has hst htb hSR x y).trans
    (gaussian_profile_heat_le_linear (sub_pos.mpr hst) ENNReal.toReal_nonneg)

omit [I.Boundaryless] [PreconnectedSpace M] in
/-- The actual kernel-column L1 distance is twice its probability-normalized total variation. -/
theorem conjugateKernelProbability_totalVariation_eq_half_integral
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x y : M) :
    ProbabilityMeasure.totalVariationDist
      (conjugateKernelProbability g K hK has hst.le htb x)
      (conjugateKernelProbability g K hK has hst.le htb y) =
      (∫ z, |K x t z s - K y t z s| ∂sliceVolume g s)/2 := by
  let : IsFiniteMeasure (sliceVolume g s) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  have hi (w : M) : Integrable (fun z => K w t z s) (sliceVolume g s) :=
    ((hK.smooth.contMDiff_spatial has hst htb).continuous.comp
      (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  exact ProbabilityMeasure.totalVariationDist_eq_half_integral_abs_sub _ _ (hi x) (hi y)
    (Eventually.of_forall fun z => (hK.positive s t has hst htb x z).le)
    (Eventually.of_forall fun z => (hK.positive s t has hst htb y z).le)
    (conjugateKernelMeasure_of_lt g K hst x) (conjugateKernelMeasure_of_lt g K hst y)
end RicciFlow.Analysis.Heat.Evolving
