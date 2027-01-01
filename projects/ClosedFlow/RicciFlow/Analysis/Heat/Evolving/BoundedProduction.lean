/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.BoundedSourceHarnack
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.MeasureTheory.Integral.RecentProduction

/-! # Integrated bounded-source production for the actual heat kernel

Source regularity and bounds are needed only on the open time interval.
Terminal source values do not affect the time integral. The intermediate
probability measure, including its terminal Dirac value, is the actual one.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian

namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Probability averaging preserves a nonnegative uniform source bound,
including an equal-time transition. -/
theorem kernelEvolution_mem_Icc_of_source_bound
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b r t C : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (har : a ≤ r) (hrt : r ≤ t) (htb : t ≤ b)
    {φ : M → ℝ} (hφ : Continuous φ) (hφb : ∀ y, φ y ∈ Icc 0 C) (x : M) :
    kernelEvolution g K r φ t x ∈ Icc 0 C := by
  let := hK.isProbabilityMeasure_conjugate har hrt htb x
  rw [hK.kernelEvolution_eq_integral har hrt htb]
  refine ⟨integral_nonneg (fun y => (hφb y).1), ?_⟩
  have hi := hφ.integrable_of_hasCompactSupport
    (μ := conjugateKernelMeasure g K t x r) (HasCompactSupport.of_compactSpace _)
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono hi (integrable_const C) (fun y => (hφb y).2)

/-- Bounded, jointly continuous sources on the open slab have genuinely
integrable heat expectations through the singular terminal transition. -/
theorem intervalIntegrable_kernelEvolution_bounded_source
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b σ t C : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (haσ : a ≤ σ) (hσt : σ < t) (htb : t ≤ b)
    {q : ℝ → M → ℝ}
    (hq : ContinuousOn (Function.uncurry q) (Ioo σ b ×ˢ univ))
    (hbound : ∀ r ∈ Ioo σ b, ∀ y, |q r y| ≤ C) (x : M) :
    IntervalIntegrable (fun r => kernelEvolution g K r (q r) t x) volume σ t := by
  have hqt := hq.mono (show Ioo σ t ×ˢ (univ : Set M) ⊆ Ioo σ b ×ˢ univ from
    fun p hp => ⟨⟨hp.1.1, hp.1.2.trans_le htb⟩, hp.2⟩)
  have hc := hK.continuousOn_conjugate_moving_integral hg (haσ.trans_lt hσt) htb x
    (J := Ioo σ t) (fun r hr => ⟨haσ.trans hr.1.le, hr.2.le⟩) q hqt
  have hc' : ContinuousOn (fun r => kernelEvolution g K r (q r) t x) (Ioo σ t) := by
    apply hc.congr
    intro r hr
    exact hK.kernelEvolution_eq_integral (haσ.trans hr.1.le) hr.2.le htb x (q r)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hσt.le]
  apply (integrable_const C).mono' (hc'.aestronglyMeasurable measurableSet_Ioo)
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards with r hr
  let := hK.isProbabilityMeasure_conjugate (haσ.trans hr.1.le) hr.2.le htb x
  rw [hK.kernelEvolution_eq_integral (haσ.trans hr.1.le) hr.2.le htb]
  have hh := norm_integral_le_of_norm_le_const
    (μ := conjugateKernelMeasure g K t x r)
    (Eventually.of_forall (fun y => show ‖q r y‖ ≤ C from by
      simpa only [Real.norm_eq_abs] using hbound r ⟨hr.1, hr.2.trans_le htb⟩ y))
  simpa only [probReal_univ, mul_one] using hh

variable [I.Boundaryless] [ConnectedSpace M]

/-- Actual-kernel production is controlled by an integrated basepoint budget
and the actual target moment. The budget is an explicit input here; entropy
consumers must derive it from their canonical entropy. -/
theorem kernelEvolution_recent_production_bound
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b σ t η C ε M₀ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (haσ : a ≤ σ) (hη : 0 < η) (hgap : η < t - σ) (htb : t ≤ b)
    (hC : 0 ≤ C) {q : ℝ → M → ℝ}
    (hq : ContinuousOn (Function.uncurry q) (Ioo σ b ×ˢ univ))
    (hqs : ∀ r ∈ Ioo σ b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (q r))
    (hbound : ∀ r ∈ Ioo σ b, ∀ y, q r y ∈ Icc 0 C)
    (hSR : ∀ r ∈ Ioo σ b, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun u => (g u).inner y V V) r)
    (x z : M)
    (hbudget : (∫ r in σ..b, kernelEvolution g K r (q r) b x) ≤ ε)
    (hmoment : (∫ y, (riemannianEDistOf (g t) z y).toReal ^ 2
      ∂conjugateKernelMeasure g K b x t) ≤ M₀) :
    0 ≤ (∫ r in σ..t, kernelEvolution g K r (q r) t z) ∧
      (∫ r in σ..t, kernelEvolution g K r (q r) t z) ≤
        Real.exp (M₀ / (4 * η)) * Real.sqrt (C * (b - σ) * ε) + C * η := by
  have hσt : σ < t := by linarith
  have hbabs (r : ℝ) (hr : r ∈ Ioo σ b) (y : M) : |q r y| ≤ C := by
    rw [abs_of_nonneg (hbound r hr y).1]
    exact (hbound r hr y).2
  have hp (r : ℝ) (hr : r ∈ Ioo σ t) :=
    kernelEvolution_mem_Icc_of_source_bound hK (haσ.trans hr.1.le) hr.2.le htb
      (hqs r ⟨hr.1, hr.2.trans_le htb⟩).continuous
      (hbound r ⟨hr.1, hr.2.trans_le htb⟩) z
  refine intervalIntegral.recent_production_bound hη hgap htb hC (Real.exp_pos _).le
    (intervalIntegrable_kernelEvolution_bounded_source hK hg haσ hσt htb hq hbabs z)
    (intervalIntegrable_kernelEvolution_bounded_source hK hg haσ (hσt.trans_le htb)
      le_rfl hq hbabs x)
    (fun r hr => (hp r hr).1) ?_ (fun r hr => (hp r hr).2) ?_ hbudget
  · intro r hr
    exact (kernelEvolution_mem_Icc_of_source_bound hK (haσ.trans hr.1.le) hr.2.le
      le_rfl (hqs r hr).continuous (hbound r hr) x).1
  · intro r hr
    have hrb : r ∈ Ioo σ b := ⟨hr.1, by linarith [hr.2]⟩
    exact kernelEvolution_bounded_source_harnack_of_gap hK hg (haσ.trans hr.1.le)
      hη (by linarith [hr.2]) htb (q r) (hqs r hrb)
      (fun y => (hbound r hrb y).1) (fun y => (hbound r hrb y).2)
      (fun w hw => hSR w ⟨hr.1.trans hw.1, hw.2.trans_le htb⟩) x z hmoment

end RicciFlow.Analysis.Heat.Evolving
