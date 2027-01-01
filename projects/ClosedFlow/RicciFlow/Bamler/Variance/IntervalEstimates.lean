/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Variance.GaussianTail
import RicciFlow.Bamler.Variance.Monotonicity
import RicciFlow.Geometry.Metric.WassersteinMoments
import RicciFlow.Analysis.Heat.Evolving.IntervalKernelMeasure
import RicciFlow.Analysis.Heat.Evolving.SetProbability

/-!
# Section 3 estimates for one actual kernel on its original interval

Bamler arXiv:2008.07093v3, Cor_conj_HK_monotone, Cor_HK_monotone_Hn,
eq_def_Hn_center, Prop_exist_H-center, Prop_nu_ball_bound and
Thm_Gaussian_integral_bound. The same original kernel and source volume occur
throughout. Variance and centers include the Dirac face; open-ball mass has
the approved positive-gap restriction. Gaussian density formulas likewise
refer only to genuine positive kernel pairs. The second printed Gaussian
arrow has an explicit continuous dimensional coefficient before geometry.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open scoped Topology Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Variance

/-- A universal continuous coefficient for the second printed Gaussian arrow. -/
def gaussianTailCoefficient (n : ℕ) (ε : ℝ) : ℝ := 2 * Real.exp (2 * Hn n / ε)

/-- Only the positive epsilon domain is needed by the source estimate. -/
theorem continuousOn_gaussianTailCoefficient (n : ℕ) :
    ContinuousOn (gaussianTailCoefficient n) (Ioi 0) := by
  apply continuousOn_const.mul
  apply Real.continuous_exp.comp_continuousOn
  exact continuousOn_const.div continuousOn_id (fun _ hε => ne_of_gt hε)

/-- The source convention C>1 holds before any geometry is chosen. -/
theorem one_lt_gaussianTailCoefficient (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    1 < gaussianTailCoefficient n ε := by
  have he : 1 ≤ Real.exp (2 * Hn n / ε) :=
    Real.one_le_exp (div_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Hn_pos n).le) hε.le)
  unfold gaussianTailCoefficient
  linarith

private theorem gaussian_arxiv_second_arrow (n : ℕ) {τ r ε : ℝ}
    (hτ : 0 < τ) (hr : 0 ≤ r) (hε : 0 < ε) :
    2 * Real.exp (-(max (r - Real.sqrt (2 * Hn n * τ)) 0)^2 / (8 * τ)) ≤
      gaussianTailCoefficient n ε * Real.exp (-r^2 / ((8 + ε) * τ)) := by
  have hh := ProbabilityTheory.gaussian_shift_exp_le hr
    (Real.sqrt_nonneg (2 * Hn n * τ)) (show 0 < 2 * τ by positivity)
    (show 0 < ε / 2 by positivity)
  have hs : (Real.sqrt (2 * Hn n * τ))^2 / ((ε / 2) * (2 * τ)) =
      2 * Hn n / ε := by
    rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) (Hn_pos n).le) hτ.le)]
    field_simp
  rw [hs, show (4 : ℝ) * (2 * τ) = 8 * τ by ring,
    show (4 + ε / 2) * (2 * τ) = (8 + ε) * τ by ring] at hh
  simpa only [gaussianTailCoefficient, mul_assoc] using mul_le_mul_of_nonneg_left hh
    (by norm_num : (0 : ℝ) ≤ 2)

end RicciFlow.Bamler.Variance

namespace RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Variance

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The integral definition of an actual center is exactly the source's
Dirac-variance definition, on every admitted ordered pair. -/
theorem IsEvolvingHeatKernelOn.isHnCenter_iff_variance
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernelOn g J K) (hJ : OrdConnected J)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) (x z : M) :
    IsHnCenter g K x t s z ↔
      (riemannianMetricVariance (g s) (Measure.dirac z)
        (conjugateKernelMeasure g K t x s)).toReal ≤
          Hn (Module.finrank ℝ E) * (t - s) := by
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have he := metricVariance_dirac_toReal_eq_integral_sq
    (conjugateKernelProbabilityOn g K hK hJ hs ht hst x) z
  change (riemannianMetricVariance (g s) (Measure.dirac z)
    (conjugateKernelMeasure g K t x s)).toReal =
    ∫ y, (riemannianEDistOf (g s) z y).toReal ^ 2
      ∂conjugateKernelMeasure g K t x s at he
  rw [he]
  exact and_iff_right hst

/-- All centers of the same actual probability satisfy the source diameter
bound, including a singleton time domain and the genuine Dirac face. -/
theorem IsHnCenter.dist_le_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernelOn g J K) (hJ : OrdConnected J)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J)
    {x z w : M} (hz : IsHnCenter g K x t s z) (hw : IsHnCenter g K x t s w) :
    (riemannianEDistOf (g s) z w).toReal ≤
      2 * Real.sqrt (Hn (Module.finrank ℝ E) * (t - s)) := by
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  exact dist_le_two_sqrt_of_secondMoment_le
    (conjugateKernelProbabilityOn g K hK hJ hs ht hz.1 x) z w hz.2 hw.2

/-- The source's two Dirac transport comparisons use the same original measure. -/
theorem IsHnCenter.wassersteinOne_dirac_le_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernelOn g J K) (hJ : OrdConnected J)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J)
    {x z : M} (hz : IsHnCenter g K x t s z) :
    (riemannianWassersteinOne (g s) (Measure.dirac z).toProbabilityMeasure
      (conjugateKernelProbabilityOn g K hK hJ hs ht hz.1 x)).toReal ≤
      Real.sqrt ((riemannianMetricVariance (g s) (Measure.dirac z)
        (conjugateKernelMeasure g K t x s)).toReal) ∧
    Real.sqrt ((riemannianMetricVariance (g s) (Measure.dirac z)
        (conjugateKernelMeasure g K t x s)).toReal) ≤
      Real.sqrt (Hn (Module.finrank ℝ E) * (t - s)) := by
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  refine ⟨?_, Real.sqrt_le_sqrt ((hK.isHnCenter_iff_variance hJ hs ht hz.1 x z).mp hz)⟩
  exact ProbabilityMeasure.wassersteinOne_toReal_le_sqrt_metricVariance
    (Measure.dirac z).toProbabilityMeasure (conjugateKernelProbabilityOn g K hK hJ hs ht hz.1 x)

/-- The approved positive-gap open-ball mass bound on the original interval. -/
theorem IsHnCenter.one_sub_inv_le_ball_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernelOn g J K) (hJ : OrdConnected J)
    {s t A : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s < t)
    {x z : M} (hz : IsHnCenter g K x t s z) (hA : 0 < A) :
    1 - A⁻¹ ≤ (conjugateKernelMeasure g K t x s).real
      (riemannianBallOf (g s) z (Real.sqrt (A * (Hn (Module.finrank ℝ E) * (t - s))))) :=
  hz.one_sub_inv_le_ball (hK s t hst (hJ.out hs ht)) le_rfl hst le_rfl hA

variable [I.Boundaryless] [NeZero (Module.finrank ℝ E)]

/-- The actual two-pole variance bound on any original interval, including
its equal-time faces. No closed restriction is requested in the Dirac case. -/
theorem IsEvolvingHeatKernelOn.metricVariance_bound
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernelOn g J K) (hJ : OrdConnected J)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
    (hSR : ∀ q ∈ interior J, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) (x y : M) :
    (riemannianMetricVariance (g s) (conjugateKernelMeasure g K t x s)
      (conjugateKernelMeasure g K t y s)).toReal ≤
      (riemannianEDistOf (g t) x y).toReal ^ 2 +
        Hn (Module.finrank ℝ E) * (t - s) := by
  rcases hst.eq_or_lt with he | hst
  · subst t
    let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
    let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
    simp only [conjugateKernelMeasure_self, riemannianMetricVariance,
      metricVariance_dirac_dirac, ENNReal.toReal_pow, sub_self, mul_zero, add_zero]
    exact le_rfl
  · have hsub := hJ.out hs ht
    exact (hK s t hst hsub).metricVariance_bound
      (metricFamilyLocallySmoothOn_of_locallySmoothOn hg hsub)
      (fun q hq => hSR q (mem_interior.mpr
        ⟨Ioo _ _, Ioo_subset_Icc_self.trans hsub, isOpen_Ioo, hq⟩))
      le_rfl hst.le le_rfl x y

/-- The source self-variance specialization has no residual distance term. -/
theorem IsEvolvingHeatKernelOn.self_variance_bound
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernelOn g J K) (hJ : OrdConnected J)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
    (hSR : ∀ q ∈ interior J, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) (x : M) :
    (riemannianMetricVariance (g s) (conjugateKernelMeasure g K t x s)
      (conjugateKernelMeasure g K t x s)).toReal ≤ Hn (Module.finrank ℝ E) * (t - s) := by
  simpa only [riemannianEDistOf_self, ENNReal.toReal_zero,
    zero_pow (by decide : 2 ≠ 0), zero_add] using
    hK.metricVariance_bound hJ hg hSR hs ht hst x x

/-- Actual super-Ricci geometry gives a center for every admitted ordered pair. -/
theorem IsEvolvingHeatKernelOn.exists_isHnCenter
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernelOn g J K) (hJ : OrdConnected J)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
    (hSR : ∀ q ∈ interior J, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) (x : M) :
    ∃ z, IsHnCenter g K x t s z := by
  rcases hst.eq_or_lt with he | hst
  · subst t
    exact ⟨x, isHnCenter_self g K x s⟩
  · have hsub := hJ.out hs ht
    exact (hK s t hst hsub).exists_isHnCenter
      (metricFamilyLocallySmoothOn_of_locallySmoothOn hg hsub)
      (fun q hq => hSR q (mem_interior.mpr
        ⟨Ioo _ _, Ioo_subset_Icc_self.trans hsub, isOpen_Ioo, hq⟩))
      le_rfl hst.le le_rfl x

omit [NeZero (Module.finrank ℝ E)] in
/-- The complete printed Gaussian chain, including its actual source-volume
identity and the comparison of the two scalar bounds. -/
theorem IsHnCenter.gaussian_tail_chain_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernelOn g J K) (hJ : OrdConnected J)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
    (hSR : ∀ q ∈ interior J, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    {s t r ε : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s < t)
    {x z : M} (hz : IsHnCenter g K x t s z) (hr : 0 ≤ r) (hε : 0 < ε) :
    (conjugateKernelMeasure g K t x s).real (riemannianBallOf (g s) z r)ᶜ =
      ∫ y in (riemannianBallOf (g s) z r)ᶜ, K x t y s ∂sliceVolume g s ∧
    (∫ y in (riemannianBallOf (g s) z r)ᶜ, K x t y s ∂sliceVolume g s) ≤
      2 * Real.exp (-(max (r - Real.sqrt (2 * Hn (Module.finrank ℝ E) * (t - s))) 0)^2 /
        (8 * (t - s))) ∧
    2 * Real.exp (-(max (r - Real.sqrt (2 * Hn (Module.finrank ℝ E) * (t - s))) 0)^2 /
        (8 * (t - s))) ≤ gaussianTailCoefficient (Module.finrank ℝ E) ε *
          Real.exp (-r^2 / ((8 + ε) * (t - s))) := by
  have hsub := hJ.out hs ht
  have hk := hK s t hst hsub
  have hb : MeasurableSet (riemannianBallOf (g s) z r)ᶜ := by
    let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
    exact (isOpen_lt (continuous_const.edist continuous_id) continuous_const).measurableSet.compl
  have he := conjugateKernelMeasure_real_eq_setIntegral hk le_rfl hst le_rfl x hb
  refine ⟨he, ?_, gaussian_arxiv_second_arrow _ (sub_pos.mpr hst) hr hε⟩
  rw [← he]
  exact hz.gaussian_tail_arxiv hk (metricFamilyLocallySmoothOn_of_locallySmoothOn hg hsub)
    le_rfl hst le_rfl
    (fun q hq => hSR q (mem_interior.mpr
        ⟨Ioo _ _, Ioo_subset_Icc_self.trans hsub, isOpen_Ioo, hq⟩)) r

end RicciFlow.Analysis.Heat.Evolving

namespace RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Variance

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- One canonical original-domain kernel supplies the entire source variance,
center and Gaussian suite. Constants precede geometry; all actual admitted time
pairs, poles, centers and scalar parameters follow the single kernel choice. -/
theorem intervalHeatKernel_variance_centers_gaussian
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : OrdConnected J)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
    (hSR : ∀ q ∈ interior J, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q) :
    let K := intervalHeatKernel g hJ hg
    let hK := isEvolvingHeatKernelOn_intervalHeatKernel g hJ hg
    ∀ (s : ℝ) (hs : s ∈ J) (t : ℝ) (ht : t ∈ J) (hst : s ≤ t) (x : M),
      (∀ y : M, (riemannianMetricVariance (g s) (conjugateKernelMeasure g K t x s)
        (conjugateKernelMeasure g K t y s)).toReal ≤ (riemannianEDistOf (g t) x y).toReal ^ 2 +
          Hn (Module.finrank ℝ E) * (t - s)) ∧
      (riemannianMetricVariance (g s) (conjugateKernelMeasure g K t x s)
        (conjugateKernelMeasure g K t x s)).toReal ≤ Hn (Module.finrank ℝ E) * (t - s) ∧
      (∀ z : M, IsHnCenter g K x t s z ↔
        (riemannianMetricVariance (g s) (Measure.dirac z)
          (conjugateKernelMeasure g K t x s)).toReal ≤ Hn (Module.finrank ℝ E) * (t - s)) ∧
      (∃ z : M, IsHnCenter g K x t s z) ∧
      (∀ z w : M, IsHnCenter g K x t s z → IsHnCenter g K x t s w →
        (riemannianEDistOf (g s) z w).toReal ≤ 2 * Real.sqrt (Hn (Module.finrank ℝ E) * (t - s))) ∧
      (∀ z : M, ∀ (_ : IsHnCenter g K x t s z),
        (riemannianWassersteinOne (g s) (Measure.dirac z).toProbabilityMeasure
          ⟨conjugateKernelMeasure g K t x s,
            hK.isProbabilityMeasure_conjugate hJ hs ht hst x⟩).toReal ≤
          Real.sqrt ((riemannianMetricVariance (g s) (Measure.dirac z)
            (conjugateKernelMeasure g K t x s)).toReal) ∧
        Real.sqrt ((riemannianMetricVariance (g s) (Measure.dirac z)
          (conjugateKernelMeasure g K t x s)).toReal) ≤
          Real.sqrt (Hn (Module.finrank ℝ E) * (t - s))) ∧
      (s = t → ∀ z : M, IsHnCenter g K x t s z ↔ z = x) ∧
      (s < t → ∀ z : M, IsHnCenter g K x t s z →
        (∀ A : ℝ, 0 < A → 1 - A⁻¹ ≤ (conjugateKernelMeasure g K t x s).real
          (riemannianBallOf (g s) z (Real.sqrt (A * (Hn (Module.finrank ℝ E) * (t - s)))))) ∧
        (∀ r ε : ℝ, 0 ≤ r → 0 < ε →
          (conjugateKernelMeasure g K t x s).real (riemannianBallOf (g s) z r)ᶜ =
            ∫ y in (riemannianBallOf (g s) z r)ᶜ, K x t y s ∂sliceVolume g s ∧
          (∫ y in (riemannianBallOf (g s) z r)ᶜ, K x t y s ∂sliceVolume g s) ≤
            2 * Real.exp (-(max (r - Real.sqrt (2 * Hn (Module.finrank ℝ E) * (t - s))) 0)^2 /
              (8 * (t - s))) ∧
          2 * Real.exp (-(max (r - Real.sqrt (2 * Hn (Module.finrank ℝ E) * (t - s))) 0)^2 /
              (8 * (t - s))) ≤ gaussianTailCoefficient (Module.finrank ℝ E) ε *
                Real.exp (-r^2 / ((8 + ε) * (t - s))))) := by
  intro K hK s hs t ht hst x
  refine ⟨hK.metricVariance_bound hJ hg hSR hs ht hst x,
    hK.self_variance_bound hJ hg hSR hs ht hst x,
    hK.isHnCenter_iff_variance hJ hs ht hst x,
    hK.exists_isHnCenter hJ hg hSR hs ht hst x, ?_, ?_, ?_, ?_⟩
  · exact fun z w hz hw => hz.dist_le_on hK hJ hs ht hw
  · exact fun z hz => hz.wassersteinOne_dirac_le_on hK hJ hs ht
  · rintro rfl z
    exact isHnCenter_same_time_iff g K x z s
  · intro hgap z hz
    exact ⟨fun A hA => hz.one_sub_inv_le_ball_on hK hJ hs ht hgap hA,
      fun r ε hr hε => hz.gaussian_tail_chain_on hK hJ hg hSR hs ht hgap hr hε⟩

/-- The general conjugate-probability source monotonicity receives its actual
kernel from raw locally smooth super-Ricci geometry. Its two density/PDE and
probability certificates contain no transport or variance conclusion. -/
theorem metricVariance_mono_of_locallySmoothOn
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : OrdConnected J)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
    (hSR : ∀ q ∈ interior J, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b)
    {k₁ k₂ : ℝ → M → ℝ} {ν₁ ν₂ : ℝ → ProbabilityMeasure M}
    (hν₁ : IsConjugateHeatProbability g a b k₁ ν₁)
    (hν₂ : IsConjugateHeatProbability g a b k₂ ν₂) :
    (riemannianMetricVariance (g a) (ν₁ a : Measure M) (ν₂ a : Measure M)).toReal +
      Hn (Module.finrank ℝ E) * a ≤
    (riemannianMetricVariance (g b) (ν₁ b : Measure M) (ν₂ b : Measure M)).toReal +
      Hn (Module.finrank ℝ E) * b := by
  let K := intervalHeatKernel g hJ hg
  have hK : IsEvolvingHeatKernelOn g J K := isEvolvingHeatKernelOn_intervalHeatKernel g hJ hg
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  · have hsub := hJ.out ha hb
    exact hν₁.metricVariance_mono hν₂
      (metricFamilyLocallySmoothOn_of_locallySmoothOn hg hsub) (hK a b hab hsub)
      (fun q hq => hSR q (mem_interior.mpr
        ⟨Ioo _ _, Ioo_subset_Icc_self.trans hsub, isOpen_Ioo, hq⟩)) hab

end RicciFlow.Analysis.Heat.Evolving
