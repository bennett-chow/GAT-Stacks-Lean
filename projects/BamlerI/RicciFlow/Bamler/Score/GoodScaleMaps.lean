/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Score.Calculus
import RicciFlow.Analysis.Heat.Evolving.MixedEnergy
import RicciFlow.MeasureTheory.ProbabilityTimeAverage
/-! # Canonical heat-score maps and their exact averaged Gram matrix

EntropyRevision iteration136, prop:canonical-gram-average. The frozen score,
scale, kernel, and conjugate measures are actual canonical objects. No super
Ricci sign is needed. Integrability includes both physical endpoints, with the
terminal conjugate measure treated as Dirac. All results are conditional on
one supplied IsEvolvingHeatKernel; existence is a separate workstream.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Bamler.Score
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The canonical heat-score map: score, pole, direction and factor are frozen. -/
def canonicalHeatScore (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (x : M) (v : TangentSpace I x) (r : ℝ) (y : M) : ℝ :=
  2 * (t-s) * kernelEvolution g K s (kernelScore K t s x v) r y

omit [I.Boundaryless] in
/-- The frozen scalar factor can equivalently be put into the initial data. -/
theorem canonicalHeatScore_eq_evolution (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (s t : ℝ) (x : M) (v : TangentSpace I x) :
    canonicalHeatScore g K s t x v =
      kernelEvolution g K s (fun y => 2 * (t-s) * kernelScore K t s x v y) := by
  funext r y
  exact (kernelEvolution_const_mul g K s r (2*(t-s)) _ y).symm

omit [I.Boundaryless] in
/-- At the initial endpoint the actual score is scaled by exactly twice the gap. -/
theorem canonicalHeatScore_initial (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (s t : ℝ) (x : M) (v : TangentSpace I x) (y : M) :
    canonicalHeatScore g K s t x v s y = 2 * (t-s) * kernelScore K t s x v y := by
  simp only [canonicalHeatScore, kernelEvolution_self]

/-- The Gram entry is the actual inner product of the actual evolving gradients. -/
def canonicalHeatScoreGram (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (x : M) (v w : TangentSpace I x) (r : ℝ) (y : M) : ℝ :=
  (g r).inner y (gradientFun (g r) (canonicalHeatScore g K s t x v r) y)
    (gradientFun (g r) (canonicalHeatScore g K s t x w r) y)

omit [I.Boundaryless] in
/-- Exact comparison with the mixed-gradient API for the same initial data. -/
theorem canonicalHeatScoreGram_eq_pairing (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (s t : ℝ) (x : M) (v w : TangentSpace I x) :
    canonicalHeatScoreGram g K s t x v w = kernelHeatGradientPairing g K s
      (fun y => 2*(t-s)*kernelScore K t s x v y)
      (fun y => 2*(t-s)*kernelScore K t s x w y) := by
  unfold canonicalHeatScoreGram kernelHeatGradientPairing
  rw [canonicalHeatScore_eq_evolution, canonicalHeatScore_eq_evolution]

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
  (has : a ≤ s) (hst : s < t) (htb : t ≤ b)

include hK has hst htb
/-- The actual heat-score map vanishes at its frozen terminal pole. -/
theorem canonicalHeatScore_terminal (x : M) (v : TangentSpace I x) :
    canonicalHeatScore g K s t x v t x = 0 := by
  rw [canonicalHeatScore, (kernelEvolution_frozen_score hK has hst htb x v).1, mul_zero]

omit [I.Boundaryless] in
/-- Smoothness is on the closed physical interval; no off-slab extension is assumed. -/
theorem canonicalHeatScore_contMDiffOn (x : M) (v : TangentSpace I x) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (canonicalHeatScore g K s t x v)) (Icc s t ×ˢ univ) := by
  rw [canonicalHeatScore_eq_evolution]
  exact (hK.smoothInitial s ⟨has, hst.trans_le htb⟩ _
    (contMDiff_const.mul (kernelScore_contMDiff hK has hst htb x v))).mono
      (fun p hp => ⟨⟨hp.1.1, hp.1.2.trans htb⟩, hp.2⟩)

include hg
/-- The genuine mixed Gram entry is time integrable against the same conjugate family. -/
theorem canonicalHeatScoreGram_intervalIntegrable (x : M) (v w : TangentSpace I x) :
    IntervalIntegrable (fun r => ∫ y, canonicalHeatScoreGram g K s t x v w r y
      ∂conjugateKernelMeasure g K t x r) volume s t := by
  simp_rw [canonicalHeatScoreGram_eq_pairing]
  exact (kernelEvolution_covariance_energy hK hg has hst htb _ _
    (continuous_const.mul (kernelScore_contMDiff hK has hst htb x v).continuous)
    (continuous_const.mul (kernelScore_contMDiff hK has hst htb x w).continuous) x).1

/-- The exact normalized averaged Gram entry equals the actual Fisher form.
There is no super-Ricci hypothesis and no orthonormality assumption is needed. -/
theorem canonicalHeatScoreGram_average (x : M) (v w : TangentSpace I x) :
    (1 / (t-s)) * (∫ r in s..t, ∫ y, canonicalHeatScoreGram g K s t x v w r y
      ∂conjugateKernelMeasure g K t x r) = kernelFisherForm hK has hst htb x v w := by
  have hv := kernelScore_contMDiff hK has hst htb x v
  have hw := kernelScore_contMDiff hK has hst htb x w
  have he := (kernelEvolution_covariance_energy hK hg has hst htb
    (fun y => 2*(t-s)*kernelScore K t s x v y)
    (fun y => 2*(t-s)*kernelScore K t s x w y)
    (continuous_const.mul hv.continuous) (continuous_const.mul hw.continuous) x).2
  simp only [integral_const_mul, kernelScore_centered hK has hst htb,
    mul_zero, sub_zero] at he
  have hi : (∫ y, (2*(t-s)*kernelScore K t s x v y) *
      (2*(t-s)*kernelScore K t s x w y) ∂conjugateKernelMeasure g K t x s) =
      4*(t-s)^2 * ∫ y, kernelScore K t s x v y * kernelScore K t s x w y
        ∂conjugateKernelMeasure g K t x s := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    ring
  rw [hi] at he
  simp_rw [canonicalHeatScoreGram_eq_pairing]
  rw [kernelFisherForm_apply]
  apply (mul_left_cancel₀ (sub_pos.mpr hst).ne')
  have hn : t-s ≠ 0 := (sub_pos.mpr hst).ne'
  have hc : (t-s) * (1/(t-s)) = 1 := by field_simp
  rw [← mul_assoc, hc, one_mul]
  nlinarith only [he]

/-- Joint Gram continuity includes both physical endpoints. -/
theorem canonicalHeatScoreGram_continuousOn (x : M) (v w : TangentSpace I x) :
    ContinuousOn (Function.uncurry (canonicalHeatScoreGram g K s t x v w))
      (Icc s t ×ˢ univ) := by
  rw [canonicalHeatScoreGram_eq_pairing]
  exact kernelHeatGradientPairing_continuousOn hK hg has hst htb _ _
    (contMDiff_const.mul (kernelScore_contMDiff hK has hst htb x v))
    (contMDiff_const.mul (kernelScore_contMDiff hK has hst htb x w))

/-- Actual Gram entries are spatially integrable, also at the terminal Dirac measure. -/
theorem integrable_canonicalHeatScoreGram (x : M) (v w : TangentSpace I x)
    {r : ℝ} (hr : r ∈ Icc s t) :
    Integrable (canonicalHeatScoreGram g K s t x v w r)
      (conjugateKernelMeasure g K t x r) := by
  let := hK.isProbabilityMeasure_conjugate (has.trans hr.1) hr.2 htb x
  have hc := (canonicalHeatScoreGram_continuousOn hK hg has hst htb x v w).comp_continuous
    (continuous_const.prodMk continuous_id) (fun y => ⟨hr, mem_univ y⟩)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Absolute spatial Gram error is genuinely integrable for any reference entry. -/
theorem integrable_canonicalHeatScoreGram_abs_sub (x : M) (v w : TangentSpace I x)
    {r : ℝ} (hr : r ∈ Icc s t) (c : ℝ) :
    Integrable (fun y => |canonicalHeatScoreGram g K s t x v w r y - c|)
      (conjugateKernelMeasure g K t x r) := by
  simp_rw [canonicalHeatScoreGram_eq_pairing]
  exact integrable_kernelHeatGradientPairing_abs_sub hK hg has hst htb _ _
    (contMDiff_const.mul (kernelScore_contMDiff hK has hst htb x v))
    (contMDiff_const.mul (kernelScore_contMDiff hK has hst htb x w)) hr x c

/-- Actual absolute Gram errors have a continuous expectation through both endpoints. -/
theorem canonicalHeatScoreGram_abs_sub_continuousOn
    (x : M) (v w : TangentSpace I x) (c : ℝ) :
    ContinuousOn (fun r => ∫ y, |canonicalHeatScoreGram g K s t x v w r y - c|
      ∂conjugateKernelMeasure g K t x r) (Icc s t) := by
  simp_rw [canonicalHeatScoreGram_eq_pairing]
  exact kernelHeatGradientPairing_abs_sub_continuousOn hK hg has hst htb _ _
    (contMDiff_const.mul (kernelScore_contMDiff hK has hst htb x v))
    (contMDiff_const.mul (kernelScore_contMDiff hK has hst htb x w)) x c

/-- The absolute space-time Gram error is finite; c=0 includes the mixed entry itself. -/
theorem canonicalHeatScoreGram_abs_sub_intervalIntegrable
    (x : M) (v w : TangentSpace I x) (c : ℝ) :
    IntervalIntegrable (fun r => ∫ y, |canonicalHeatScoreGram g K s t x v w r y - c|
      ∂conjugateKernelMeasure g K t x r) volume s t := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hst.le]
  exact canonicalHeatScoreGram_abs_sub_continuousOn hK hg has hst htb x v w c

/-- Each reference entry has its necessary averaged absolute-error lower bound. -/
theorem canonicalHeatScoreGram_abs_error_ge
    (x : M) (v w : TangentSpace I x) (c : ℝ) :
    |kernelFisherForm hK has hst htb x v w - c| ≤
      (1/(t-s)) * ∫ r in s..t, ∫ y, |canonicalHeatScoreGram g K s t x v w r y - c|
        ∂conjugateKernelMeasure g K t x r := by
  rw [← canonicalHeatScoreGram_average hK hg has hst htb]
  exact abs_probability_time_average_sub_le _ _ hst c
    (fun r hr => hK.isProbabilityMeasure_conjugate (has.trans hr.1) hr.2 htb x)
    (fun r hr => integrable_canonicalHeatScoreGram hK hg has hst htb x v w hr)
    (canonicalHeatScoreGram_intervalIntegrable hK hg has hst htb x v w)
    (canonicalHeatScoreGram_abs_sub_intervalIntegrable hK hg has hst htb x v w c)

variable {ι : Type*} [Fintype ι]

/-- The actual finite entrywise absolute error is spatially integrable at every time. -/
theorem integrable_canonicalHeatScoreGram_matrix_error
    (x : M) (e : ι → TangentSpace I x) (C : ι → ι → ℝ)
    {r : ℝ} (hr : r ∈ Icc s t) :
    Integrable (fun y => ∑ i, ∑ j, |canonicalHeatScoreGram g K s t x (e i) (e j) r y - C i j|)
      (conjugateKernelMeasure g K t x r) := by
  apply integrable_finsetSum
  intro i hi
  apply integrable_finsetSum
  intro j hj
  exact integrable_canonicalHeatScoreGram_abs_sub hK hg has hst htb x (e i) (e j) hr (C i j)

/-- The actual finite entrywise absolute error is time integrable, including endpoints. -/
theorem canonicalHeatScoreGram_matrix_error_intervalIntegrable
    (x : M) (e : ι → TangentSpace I x) (C : ι → ι → ℝ) :
    IntervalIntegrable (fun r => ∫ y, ∑ i, ∑ j,
      |canonicalHeatScoreGram g K s t x (e i) (e j) r y - C i j|
        ∂conjugateKernelMeasure g K t x r) volume s t := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hst.le]
  apply hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x
    (fun r hr => ⟨has.trans hr.1, hr.2⟩)
  apply continuousOn_finsetSum
  intro i hi
  apply continuousOn_finsetSum
  intro j hj
  exact ((canonicalHeatScoreGram_continuousOn hK hg has hst htb x (e i) (e j)).sub
    continuousOn_const).abs

/-- Any finite constant reference matrix gives a necessary averaged error bound.
The vectors need not be independent or orthonormal. -/
theorem canonicalHeatScoreGram_matrix_error_ge
    (x : M) (e : ι → TangentSpace I x) (C : ι → ι → ℝ) :
    (∑ i, ∑ j, |kernelFisherForm hK has hst htb x (e i) (e j) - C i j|) ≤
      (1/(t-s)) * ∫ r in s..t, ∫ y, ∑ i, ∑ j,
        |canonicalHeatScoreGram g K s t x (e i) (e j) r y - C i j|
          ∂conjugateKernelMeasure g K t x r := by
  have h := finset_abs_probability_time_average_sub_le
    (fun r => conjugateKernelMeasure g K t x r) (Finset.univ : Finset (ι × ι))
    (fun p => canonicalHeatScoreGram g K s t x (e p.1) (e p.2)) hst
    (fun p => C p.1 p.2)
    (fun r hr => hK.isProbabilityMeasure_conjugate (has.trans hr.1) hr.2 htb x)
    (fun p _ r hr => integrable_canonicalHeatScoreGram hK hg has hst htb x (e p.1) (e p.2) hr)
    (fun p _ r hr => integrable_canonicalHeatScoreGram_abs_sub hK hg has hst htb x
      (e p.1) (e p.2) hr (C p.1 p.2))
    (fun p _ => canonicalHeatScoreGram_intervalIntegrable hK hg has hst htb x (e p.1) (e p.2))
    (fun p _ => canonicalHeatScoreGram_abs_sub_intervalIntegrable hK hg has hst htb x
      (e p.1) (e p.2) (C p.1 p.2))
  simpa only [canonicalHeatScoreGram_average hK hg has hst htb, Fintype.sum_prod_type] using h

/-- The blueprint's necessary entrywise Gram-error bound for an orthonormal
reference matrix. It actually holds for every finite family of tangent vectors. -/
theorem canonicalHeatScoreGram_identity_error_ge [DecidableEq ι]
    (x : M) (e : ι → TangentSpace I x) :
    (∑ i, ∑ j, |kernelFisherForm hK has hst htb x (e i) (e j) - if i=j then 1 else 0|) ≤
      (1/(t-s)) * ∫ r in s..t, ∫ y, ∑ i, ∑ j,
        |canonicalHeatScoreGram g K s t x (e i) (e j) r y - if i=j then 1 else 0|
          ∂conjugateKernelMeasure g K t x r :=
  canonicalHeatScoreGram_matrix_error_ge hK hg has hst htb x e (fun i j => if i=j then 1 else 0)
end RicciFlow.Bamler.Score
