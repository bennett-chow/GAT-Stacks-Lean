/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashRicciInterval
import RicciFlow.Bamler.Entropy.ZeroDimensional
import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm

/-!
# Original-domain Nash estimates in every dimension

Positive dimension uses the actual Ricci producers. In dimension zero the
actual full kernel has density one, the original Nash entropy and potential
vanish, and tangent/scalar curvature quantities vanish intrinsically.
No impossible positive-dimensional premise is used for the zero branch.
The comparison retains the approved original-reference scalar correction.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual original kernel potential vanishes at every admitted positive
gap on a preconnected zero-dimensional manifold. -/
theorem kernelPotential_eq_zero_on_of_finrank_eq_zero [PreconnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernelOn g J K) (hn : Module.finrank ℝ E = 0)
    {s t : ℝ} (hst : s < t) (hwindow : Icc s t ⊆ J) (x y : M) :
    kernelPotential g K s t x y = 0 := by
  have hv := (hK s t hst hwindow).eq_one_of_finrank_eq_zero hn le_rfl hst le_rfl x y
  simp only [kernelPotential, hv, Real.log_one, hn, Nat.cast_zero, zero_div,
    zero_mul, neg_zero, sub_zero]

/-- The original-domain squared Nash gradient estimate in every dimension. -/
theorem pointedNashEntropy_gradient_sq_le_all_dimensions_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {s t : ℝ} (hst : s < t) (hwindow : Icc s t ⊆ J)
    (x : M) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (g s) y) :
    (g t).inner x
      (gradientFun (g t) (pointedNashEntropy g K s t) x)
      (gradientFun (g t) (pointedNashEntropy g K s t) x) ≤
        (Module.finrank ℝ E : ℝ) / (2 * (t - s)) - Rmin := by
  by_cases hn : Module.finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hn
    have hv : gradientFun (g t) (pointedNashEntropy g K s t) x = 0 :=
      Subsingleton.elim (α := E) _ _
    have hR0 : Rmin ≤ 0 := by
      simpa only [metricScalarAt_eq_zero_of_finrank_eq_zero (g s) hn x] using hR x
    simpa only [hv, map_zero, zero_apply, hn, Nat.cast_zero, zero_div, zero_sub] using
      (neg_nonneg.mpr hR0)
  · exact pointedNashEntropy_gradient_sq_le_on hflow hK hst hwindow
      (Nat.pos_of_ne_zero hn) x Rmin hR

/-- The original-domain Nash gradient norm estimate in every dimension. -/
theorem pointedNashEntropy_gradient_le_all_dimensions_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {s t : ℝ} (hst : s < t) (hwindow : Icc s t ⊆ J)
    (x : M) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (g s) y) :
    Real.sqrt ((g t).inner x
      (gradientFun (g t) (pointedNashEntropy g K s t) x)
      (gradientFun (g t) (pointedNashEntropy g K s t) x)) ≤
        Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (t - s)) - Rmin) := by
  exact Real.sqrt_le_sqrt
    (pointedNashEntropy_gradient_sq_le_all_dimensions_on hflow hK hst hwindow x Rmin hR)

/-- The original-domain Nash Lipschitz estimate in every dimension. -/
theorem pointedNashEntropy_lipschitz_all_dimensions_on [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {s t : ℝ} (hst : s < t) (hwindow : Icc s t ⊆ J)
    (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (g s) y) :
    letI := (g t).toPseudoMetricSpace
    LipschitzWith
      ⟨Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (t - s)) - Rmin), Real.sqrt_nonneg _⟩
      (pointedNashEntropy g K s t) := by
  let := (g t).toPseudoMetricSpace
  by_cases hn : Module.finrank ℝ E = 0
  · have hzero : pointedNashEntropy g K s t = fun _ => 0 :=
      funext fun x => pointedNashEntropy_eq_zero_on_interval_of_finrank_eq_zero
        hK hn hst hwindow x
    rw [hzero]
    exact LipschitzWith.const' 0
  · exact pointedNashEntropy_lipschitz_on hflow hK hst hwindow
      (Nat.pos_of_ne_zero hn) Rmin hR

/-- The original-domain corrected common-slice Nash comparison estimate in every dimension. -/
theorem pointedNashEntropy_comparison_all_dimensions_on [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) (hJ : OrdConnected J)
    {s r t₁ t₂ : ℝ} (hs : s ∈ J) (hr : r ∈ J)
    (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J)
    (hsr : s < r) (hrt₁ : r ≤ t₁) (hrt₂ : r ≤ t₂)
    (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (g s) y) (x₁ x₂ : M) :
    letI := (g r).toPseudoMetricSpace
    pointedNashEntropy g K s t₁ x₁ - pointedNashEntropy g K s t₂ x₂ ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin) *
        (ProbabilityMeasure.wassersteinOne
          (conjugateKernelProbabilityOn g K hK hJ hr ht₁ hrt₁ x₁)
          (conjugateKernelProbabilityOn g K hK hJ hr ht₂ hrt₂ x₂)).toReal +
      (Module.finrank ℝ E : ℝ) / 2 * Real.log ((t₂ - s) / (r - s)) := by
  by_cases hn : Module.finrank ℝ E = 0
  · have hN₁ := pointedNashEntropy_eq_zero_on_interval_of_finrank_eq_zero hK hn
      (hsr.trans_le hrt₁) (hJ.out hs ht₁) x₁
    have hN₂ := pointedNashEntropy_eq_zero_on_interval_of_finrank_eq_zero hK hn
      (hsr.trans_le hrt₂) (hJ.out hs ht₂) x₂
    rw [hN₁, hN₂, hn]
    simp only [Nat.cast_zero, zero_div, zero_mul, add_zero, sub_self]
    exact mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  · exact pointedNashEntropy_comparison_on hflow hK hJ hs hr ht₁ ht₂ hsr hrt₁ hrt₂
      (Nat.pos_of_ne_zero hn) Rmin hR x₁ x₂

/-- The original-domain kernel potential energy estimate in every dimension. -/
theorem kernelPotential_energy_le_all_dimensions_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {s t : ℝ} (hst : s < t) (hwindow : Icc s t ⊆ J)
    (x : M) :
    (∫ y, (t - s) * ((g s).inner y
      (gradientFun (g s) (kernelPotential g K s t x) y)
      (gradientFun (g s) (kernelPotential g K s t x) y) +
      metricScalarAt (g s) y) ∂conjugateKernelMeasure g K t x s) ≤
        (Module.finrank ℝ E : ℝ) / 2 := by
  by_cases hn : Module.finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hn
    have hv (y : M) : gradientFun (g s) (kernelPotential g K s t x) y = 0 :=
      Subsingleton.elim (α := E) _ _
    simp only [hv, map_zero, metricScalarAt_eq_zero_of_finrank_eq_zero (g s) hn,
      add_zero, mul_zero, integral_zero, hn, Nat.cast_zero, zero_div, le_refl]
  · exact kernelPotential_energy_le_on hflow hK hst hwindow (Nat.pos_of_ne_zero hn) x

/-- The original-domain centered kernel potential square estimate in every dimension. -/
theorem kernelPotential_centered_square_le_all_dimensions_on [PreconnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K)
    {s t : ℝ} (hst : s < t) (hwindow : Icc s t ⊆ J)
    (x : M) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (g s) y) :
    (∫ y, (kernelPotential g K s t x y - pointedNashEntropy g K s t x -
      (Module.finrank ℝ E : ℝ) / 2) ^ 2 ∂conjugateKernelMeasure g K t x s) ≤
        (Module.finrank ℝ E : ℝ) - 2 * (t - s) * Rmin := by
  by_cases hn : Module.finrank ℝ E = 0
  · have hf (y : M) := kernelPotential_eq_zero_on_of_finrank_eq_zero hK hn hst hwindow x y
    have hN := pointedNashEntropy_eq_zero_on_interval_of_finrank_eq_zero hK hn hst hwindow x
    have hR0 : Rmin ≤ 0 := by
      simpa only [metricScalarAt_eq_zero_of_finrank_eq_zero (g s) hn x] using hR x
    simp only [hf, hN, hn, Nat.cast_zero, zero_div, sub_zero, zero_pow (by decide : 2 ≠ 0),
      integral_zero, zero_sub]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hst.le)) hR0)
  · exact kernelPotential_centered_square_le_on hflow hK hst hwindow
      (Nat.pos_of_ne_zero hn) x Rmin hR

end RicciFlow.Bamler.Entropy
