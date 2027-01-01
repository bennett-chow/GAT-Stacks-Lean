/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import RicciFlow.Analysis.Heat.Evolving.BochnerComponents
import RicciFlow.Bamler.Score.DirichletForm
import RicciFlow.Bamler.Score.DefectLocalization
import RicciFlow.Analysis.Parabolic.MixedBochnerDissipation
import RicciFlow.Analysis.Heat.Evolving.KernelSpaceTime
/-! # Actual unweighted heat-score production

EntropyRevision iteration136 prop:score-unweighted-production. The signed
mixed identity uses the actual initial Dirichlet form and the full ambient
Fisher endomorphism. Genuine space-time and time integrability justify the
finite-family Hessian and metric-defect bounds. Unweighted means no extra
time factor: the same conjugate-kernel probability remains in every integral.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Bamler.Score
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual unweighted-in-time mixed production, retaining the conjugate probability. -/
def canonicalHeatScoreMixedProduction (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (s t : ℝ) (x : M) (v w : TangentSpace I x) : ℝ :=
  ∫ r in s..t, kernelEvolution g K r
    (canonicalHeatScoreMixedDissipation g K s t x v w r) t x

private def canonicalHeatScoreDiagonalProduction (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (s t : ℝ) (x : M) (v : TangentSpace I x) : ℝ :=
  ∫ r in s..t, kernelEvolution g K r
    (heatBochnerDissipation g s t (canonicalHeatScore g K s t x v) r) t x

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
  (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
include hK hg has hst htb

/-- Genuine absolute product-space integrability for the actual unweighted mixed production.
The reference volume is dg_s and its density is the actual K times volume ratio. -/
theorem canonicalHeatScoreMixedProduction_spaceTime_integrable (x : M)
    (v w : TangentSpace I x) :
    Integrable (fun p : ℝ × M => conjugateKernelReferenceDensity g K (g s) t x p.1 p.2 *
      canonicalHeatScoreMixedDissipation g K s t x v w p.1 p.2)
      ((volume.restrict (Ioo s t)).prod (riemannianVolumeMeasure I M (g s))) := by
  apply conjugateKernel_spaceTime_integrable hK has hst htb hg (g s) x
    (fun r y => canonicalHeatScoreMixedDissipation g K s t x v w r y)
  exact (canonicalHeatScoreMixedDissipation_contMDiffOn hK hg has hst htb x v w).continuousOn

/-- Actual Fubini, with no mixed-integrability assumption and no second kernel. -/
theorem canonicalHeatScoreMixedProduction_eq_spaceTime (x : M) (v w : TangentSpace I x) :
    canonicalHeatScoreMixedProduction g K s t x v w =
      ∫ p : ℝ × M, conjugateKernelReferenceDensity g K (g s) t x p.1 p.2 *
        canonicalHeatScoreMixedDissipation g K s t x v w p.1 p.2
        ∂((volume.restrict (Ioo s t)).prod (riemannianVolumeMeasure I M (g s))) := by
  rw [conjugateKernel_spaceTime_integral hK has hst htb hg (g s) x
    (fun r y => canonicalHeatScoreMixedDissipation g K s t x v w r y)
    (canonicalHeatScoreMixedDissipation_contMDiffOn hK hg has hst htb x v w).continuousOn]
  apply intervalIntegral.integral_congr_Ioo_of_le hst.le
  intro r hr
  dsimp only
  rw [hK.kernelEvolution_eq_integral (has.trans hr.1.le) hr.2.le htb]

/-- The signed mixed time integrand is genuinely interval integrable. -/
theorem canonicalHeatScoreMixedProduction_intervalIntegrable (x : M) (v w : TangentSpace I x) :
    IntervalIntegrable (fun r => kernelEvolution g K r
      (canonicalHeatScoreMixedDissipation g K s t x v w r) t x) volume s t := by
  have hc := hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x
    (fun r hr => ⟨has.trans hr.1, hr.2⟩)
    (canonicalHeatScoreMixedDissipation g K s t x v w)
    (canonicalHeatScoreMixedDissipation_contMDiffOn hK hg has hst htb x v w).continuousOn
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) hst.le
  apply hi.congr_uIoo
  intro r hr
  rw [uIoo_of_le hst.le] at hr
  dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq]
  rw [hK.kernelEvolution_eq_integral (has.trans hr.1.le) hr.2.le htb]

private theorem canonicalHeatScoreDiagonalProduction_intervalIntegrable (x : M)
    (v : TangentSpace I x) :
    IntervalIntegrable (fun r => kernelEvolution g K r
      (heatBochnerDissipation g s t (canonicalHeatScore g K s t x v) r) t x) volume s t :=
  canonicalHeatScoreMixedProduction_intervalIntegrable hK hg has hst htb x v v

private theorem canonicalHeatScoreDiagonalProduction_eq (x : M) (v : TangentSpace I x) :
    canonicalHeatScoreDiagonalProduction g K s t x v =
      canonicalHeatScoreDirichletForm hK hg has hst htb x v v -
        (g t).inner x (kernelFisherEndomorphism hK has hst htb x v)
          (kernelFisherEndomorphism hK has hst htb x v) := by
  let φ := fun y => 2 * (t - s) * kernelScore K t s x v y
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ :=
    contMDiff_const.mul (kernelScore_contMDiff hK has hst htb x v)
  have h := kernelEvolution_gradient_deficit hK hg has hst htb φ hφ x
  have he : kernelEvolution g K s φ = canonicalHeatScore g K s t x v :=
    (canonicalHeatScore_eq_evolution g K s t x v).symm
  have hi : φ = canonicalHeatScore g K s t x v s := by
    funext y
    exact (canonicalHeatScore_initial g K s t x v y).symm
  unfold kernelHeatDissipation at h
  rw [he, hi, hK.kernelEvolution_eq_integral has hst.le htb] at h
  simpa only [canonicalHeatScoreDiagonalProduction, canonicalHeatScoreDirichletForm_apply,
    canonicalHeatScoreGram, canonicalHeatScore_gradient_eq_endomorphism hK has hst htb] using h.symm

private theorem canonicalHeatScoreMixedDissipation_polarize (x : M)
    (v w : TangentSpace I x) {r : ℝ} (hr : r ∈ Icc s t) (y : M) :
    heatBochnerDissipation g s t (canonicalHeatScore g K s t x (v + w)) r y -
      heatBochnerDissipation g s t (canonicalHeatScore g K s t x v) r y -
        heatBochnerDissipation g s t (canonicalHeatScore g K s t x w) r y =
          2 * canonicalHeatScoreMixedDissipation g K s t x v w r y := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) :=
    fun _ => inferInstanceAs (NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ))
  let : ∀ y : M, NormedSpace ℝ (TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) :=
    fun _ => inferInstanceAs (NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ))
  have hg' := hg.contMDiffOn.mono (t := Icc s t ×ˢ univ)
    (fun p hp => ⟨⟨has.trans hp.1.1, hp.1.2.trans htb⟩, hp.2⟩)
  have ht := ContMDiffWithinAt.fiberwise_time_contDiffWithinAt
    (I := I) (F := E →L[ℝ] E →L[ℝ] ℝ)
    (V := fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (f := fun q y => (g q).inner y) (hg' (r, y) ⟨hr, mem_univ y⟩) (mem_univ y)
  have hp := heatBochnerDissipation_polarize g (uniqueDiffOn_Icc hst r hr) y
    (ht.differentiableWithinAt (by simp))
    (canonicalHeatScore_slice_contMDiff hK has hst htb x v hr)
    (canonicalHeatScore_slice_contMDiff hK has hst htb x w hr)
  have he : heatBochnerDissipation g s t (canonicalHeatScore g K s t x (v + w)) r y =
      heatBochnerDissipation g s t
        (canonicalHeatScore g K s t x v + canonicalHeatScore g K s t x w) r y := by
    simp only [heatBochnerDissipation, canonicalHeatScore_add hK has hst htb x v w hr,
      Pi.add_apply]
  rw [he]
  exact hp

/-- Actual mixed integral is the polarization of actual diagonal integrals. -/
private theorem canonicalHeatScoreMixedProduction_polarize (x : M) (v w : TangentSpace I x) :
    canonicalHeatScoreMixedProduction g K s t x v w =
      (canonicalHeatScoreDiagonalProduction g K s t x (v + w) -
        canonicalHeatScoreDiagonalProduction g K s t x v -
        canonicalHeatScoreDiagonalProduction g K s t x w) / 2 := by
  have hpoint (r : ℝ) (hr : r ∈ Ioo s t) :
      kernelEvolution g K r
        (canonicalHeatScoreMixedDissipation g K s t x v w r) t x =
        (kernelEvolution g K r
          (heatBochnerDissipation g s t (canonicalHeatScore g K s t x (v + w)) r) t x -
        kernelEvolution g K r
          (heatBochnerDissipation g s t (canonicalHeatScore g K s t x v) r) t x -
        kernelEvolution g K r
          (heatBochnerDissipation g s t (canonicalHeatScore g K s t x w) r) t x) / 2 := by
    let := hK.isProbabilityMeasure_conjugate (has.trans hr.1.le) hr.2.le htb x
    have hi (η : TangentSpace I x) :
        Integrable (heatBochnerDissipation g s t (canonicalHeatScore g K s t x η) r)
          (conjugateKernelMeasure g K t x r) := by
      have hc :=
        (canonicalHeatScoreMixedDissipation_contMDiffOn hK hg has hst htb x η η).continuousOn
      exact (hc.comp_continuous (continuous_const.prodMk continuous_id)
        (fun y => ⟨⟨hr.1.le, hr.2.le⟩, mem_univ y⟩)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    simp only [hK.kernelEvolution_eq_integral (has.trans hr.1.le) hr.2.le htb]
    have he : canonicalHeatScoreMixedDissipation g K s t x v w r = fun y =>
        (heatBochnerDissipation g s t (canonicalHeatScore g K s t x (v + w)) r y -
          heatBochnerDissipation g s t (canonicalHeatScore g K s t x v) r y -
            heatBochnerDissipation g s t (canonicalHeatScore g K s t x w) r y) / 2 := by
      funext y
      linarith only [canonicalHeatScoreMixedDissipation_polarize hK hg has hst htb x v w
        ⟨hr.1.le,hr.2.le⟩ y]
    have hi1 := integral_sub ((hi (v + w)).sub (hi v)) (hi w)
    simp only [Pi.sub_apply] at hi1
    rw [he, integral_div, hi1, integral_sub (hi (v + w)) (hi v)]
  unfold canonicalHeatScoreMixedProduction
  rw [intervalIntegral.integral_congr_Ioo_of_le hst.le hpoint,
    intervalIntegral.integral_div,
    intervalIntegral.integral_sub
      ((canonicalHeatScoreDiagonalProduction_intervalIntegrable hK hg has hst htb x (v + w)).sub
        (canonicalHeatScoreDiagonalProduction_intervalIntegrable hK hg has hst htb x v))
      (canonicalHeatScoreDiagonalProduction_intervalIntegrable hK hg has hst htb x w),
    intervalIntegral.integral_sub
      (canonicalHeatScoreDiagonalProduction_intervalIntegrable hK hg has hst htb x (v + w))
      (canonicalHeatScoreDiagonalProduction_intervalIntegrable hK hg has hst htb x v)]
  rfl

/-- Exact mixed identity with the actual full terminal gradient Gram form. -/
theorem canonicalHeatScoreMixedProduction_eq (x : M) (v w : TangentSpace I x) :
    canonicalHeatScoreMixedProduction g K s t x v w =
      (canonicalHeatScoreDirichletForm hK hg has hst htb x v w -
        (g t).inner x (kernelFisherEndomorphism hK has hst htb x v)
          (kernelFisherEndomorphism hK has hst htb x w)) := by
  rw [canonicalHeatScoreMixedProduction_polarize hK hg has hst htb]
  simp only [canonicalHeatScoreDiagonalProduction_eq hK hg has hst htb,
    map_add, add_apply, LinearMap.add_apply]
  rw [canonicalHeatScoreDirichletForm_symm hK hg has hst htb x w v,
    (g t).symm x (kernelFisherEndomorphism hK has hst htb x w)
      (kernelFisherEndomorphism hK has hst htb x v)]
  ring

/-- The full endomorphism square occurs before any subspace restriction. -/
theorem canonicalHeatScoreMixedProduction_eq_endomorphism (x : M) (v w : TangentSpace I x) :
    let A := kernelFisherEndomorphism hK has hst htb x
    canonicalHeatScoreMixedProduction g K s t x v w = (g t).inner x v
      ((canonicalHeatScoreDirichletEndomorphism hK hg has hst htb x - A.comp A) w) := by
  dsimp only
  rw [canonicalHeatScoreMixedProduction_eq hK hg has hst htb,
    kernelFisherEndomorphism_square_pairing hK has hst htb]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  simp only [canonicalHeatScoreDirichletEndomorphism_pairing hK hg has hst htb]

/-- Actual unweighted-in-time Hessian energy, with the conjugate probability retained. -/
def canonicalHeatScoreHessianProduction (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (s t : ℝ) (x : M) (v : TangentSpace I x) : ℝ :=
  ∫ r in s..t, kernelEvolution g K r (canonicalHeatScoreHessianNormSq g K s t x v r) t x

/-- Actual unweighted-in-time metric-derivative plus Ricci production. -/
def canonicalHeatScoreMetricProduction (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (s t : ℝ) (x : M) (v : TangentSpace I x) : ℝ :=
  ∫ r in s..t, kernelEvolution g K r
    (heatMetricDefect g s t (canonicalHeatScore g K s t x v) r) t x

/-- Both actual components have genuine time integrability. -/
theorem canonicalHeatScoreProduction_intervalIntegrable (x : M) (v : TangentSpace I x) :
    IntervalIntegrable (fun r => kernelEvolution g K r
      (canonicalHeatScoreHessianNormSq g K s t x v r) t x) volume s t ∧
    IntervalIntegrable (fun r => kernelEvolution g K r
      (heatMetricDefect g s t (canonicalHeatScore g K s t x v) r) t x) volume s t := by
  have h := kernelHeatBochner_weighted_integrable hK hg has hst htb
    (fun y => 2 * (t - s) * kernelScore K t s x v y)
    (contMDiff_const.mul (kernelScore_contMDiff hK has hst htb x v)) x
    (fun _ => 1) continuousOn_const
  simp only [one_mul, kernelHeatHessianEnergy, kernelHeatMetricDefect,
    ← canonicalHeatScore_eq_evolution] at h
  exact h

/-- The signed diagonal production splits into its actual Hessian and metric parts. -/
theorem canonicalHeatScoreMixedProduction_self (x : M) (v : TangentSpace I x) :
    canonicalHeatScoreMixedProduction g K s t x v v =
      2 * canonicalHeatScoreHessianProduction g K s t x v +
        canonicalHeatScoreMetricProduction g K s t x v := by
  have h := kernelHeatDissipation_weighted_components hK hg has hst htb
    (fun y => 2 * (t - s) * kernelScore K t s x v y)
    (contMDiff_const.mul (kernelScore_contMDiff hK has hst htb x v)) x
    (fun _ => 1) continuousOn_const
  simp only [one_mul, kernelHeatDissipation, kernelHeatHessianEnergy, kernelHeatMetricDefect,
    ← canonicalHeatScore_eq_evolution] at h
  exact h

/-- The two unweighted components are separately nonnegative under interior super-Ricci. -/
theorem canonicalHeatScoreProduction_nonneg (x : M) (v : TangentSpace I x)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r) :
    0 ≤ canonicalHeatScoreHessianProduction g K s t x v ∧
      0 ≤ canonicalHeatScoreMetricProduction g K s t x v := by
  have h := kernelHeatBochner_weighted_nonneg hK hg has hst htb
    (fun y => 2 * (t - s) * kernelScore K t s x v y)
    (contMDiff_const.mul (kernelScore_contMDiff hK has hst htb x v)) x
    (fun _ => 1) continuousOn_const (fun _ _ => zero_le_one) hSR
  simp only [one_mul, kernelHeatHessianEnergy, kernelHeatMetricDefect,
    ← canonicalHeatScore_eq_evolution] at h
  exact h

/-- Actual kernel-weighted Hessian production is absolutely integrable on space-time. -/
theorem canonicalHeatScoreHessianProduction_spaceTime_integrable (x : M)
    (v : TangentSpace I x) :
    Integrable (fun p : ℝ × M => conjugateKernelReferenceDensity g K (g s) t x p.1 p.2 *
      canonicalHeatScoreHessianNormSq g K s t x v p.1 p.2)
      ((volume.restrict (Ioo s t)).prod (riemannianVolumeMeasure I M (g s))) :=
  conjugateKernel_spaceTime_integrable hK has hst htb hg (g s) x _
    (canonicalHeatScoreHessianNormSq_contMDiffOn hK hg has hst htb x v).continuousOn

/-- The finite-family Hessian integral is exactly the sum of actual individual energies. -/
theorem canonicalHeatScoreHessianProduction_sum (x : M) {ι : Type*}
    (J : Finset ι) (v : ι → TangentSpace I x) :
    (∫ r in s..t, ∫ y, ∑ i ∈ J, canonicalHeatScoreHessianNormSq g K s t x (v i) r y
      ∂conjugateKernelMeasure g K t x r) =
      ∑ i ∈ J, canonicalHeatScoreHessianProduction g K s t x (v i) := by
  have he (r : ℝ) (hr : r ∈ Ioo s t) :
      (∫ y, ∑ i ∈ J, canonicalHeatScoreHessianNormSq g K s t x (v i) r y
        ∂conjugateKernelMeasure g K t x r) =
        ∑ i ∈ J, kernelEvolution g K r
          (canonicalHeatScoreHessianNormSq g K s t x (v i) r) t x := by
    let := hK.isProbabilityMeasure_conjugate (has.trans hr.1.le) hr.2.le htb x
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i hi
      exact (hK.kernelEvolution_eq_integral (has.trans hr.1.le) hr.2.le htb x _).symm
    · intro i hi
      have hc :=
        (canonicalHeatScoreHessianNormSq_contMDiffOn hK hg has hst htb x (v i)).continuousOn
      exact (hc.comp_continuous (continuous_const.prodMk continuous_id)
          (fun y => ⟨⟨hr.1.le, hr.2.le⟩, mem_univ y⟩)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
  rw [intervalIntegral.integral_congr_Ioo_of_le hst.le he,
    intervalIntegral.integral_finsetSum
      (fun i _ => (canonicalHeatScoreProduction_intervalIntegrable hK hg has hst htb x (v i)).1)]
  rfl

/-- Trace control uses the full ambient Fisher square and needs only unit vectors. -/
theorem canonicalHeatScoreMixedProduction_sum_le (x : M) {ι : Type*}
    (J : Finset ι) (v : ι → TangentSpace I x) (hv : ∀ i ∈ J, (g t).inner x (v i) (v i) = 1)
    (δ ρ : ℝ)
    (hδ : (∑ i ∈ J, (1 - kernelFisherForm hK has hst htb x (v i) (v i))) ≤ δ)
    (hρ : (∑ i ∈ J, (canonicalHeatScoreDirichletForm hK hg has hst htb x (v i) (v i) -
      kernelFisherForm hK has hst htb x (v i) (v i))) ≤ ρ) :
    (∑ i ∈ J, canonicalHeatScoreMixedProduction g K s t x (v i) (v i)) ≤ δ + ρ := by
  have hp (i : ι) (hi : i ∈ J) :
      canonicalHeatScoreMixedProduction g K s t x (v i) (v i) ≤
        (1 - kernelFisherForm hK has hst htb x (v i) (v i)) +
        (canonicalHeatScoreDirichletForm hK hg has hst htb x (v i) (v i) -
          kernelFisherForm hK has hst htb x (v i) (v i)) := by
    have hn := metric_inner_self_nonneg (g t) x
      (v i - kernelFisherEndomorphism hK has hst htb x (v i))
    simp only [map_sub, sub_apply] at hn
    rw [(g t).symm x (kernelFisherEndomorphism hK has hst htb x (v i)) (v i),
      kernelFisherEndomorphism_pairing hK has hst htb, hv i hi] at hn
    rw [canonicalHeatScoreMixedProduction_eq hK hg has hst htb]
    linarith
  have h := Finset.sum_le_sum hp
  rw [Finset.sum_add_distrib] at h
  linarith

/-- Actual metric production density is smooth on the original closed slab. -/
theorem canonicalHeatScoreMetricDefect_contMDiffOn (x : M) (v : TangentSpace I x) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (heatMetricDefect g s t (canonicalHeatScore g K s t x v)))
      (Icc s t ×ˢ univ) := by
  have h := (kernelHeatBochner_components_contMDiffOn hK hg has hst htb
    (fun y => 2 * (t - s) * kernelScore K t s x v y)
    (contMDiff_const.mul (kernelScore_contMDiff hK has hst htb x v))).2
  rw [← canonicalHeatScore_eq_evolution] at h
  exact h

/-- Actual metric production has genuine absolute space-time integrability. -/
theorem canonicalHeatScoreMetricProduction_spaceTime_integrable (x : M)
    (v : TangentSpace I x) :
    Integrable (fun p : ℝ × M => conjugateKernelReferenceDensity g K (g s) t x p.1 p.2 *
      heatMetricDefect g s t (canonicalHeatScore g K s t x v) p.1 p.2)
      ((volume.restrict (Ioo s t)).prod (riemannianVolumeMeasure I M (g s))) :=
  conjugateKernel_spaceTime_integrable hK has hst htb hg (g s) x _
    (canonicalHeatScoreMetricDefect_contMDiffOn hK hg has hst htb x v).continuousOn

/-- The finite-family metric integral is exactly the sum of actual individual energies. -/
theorem canonicalHeatScoreMetricProduction_sum (x : M) {ι : Type*}
    (J : Finset ι) (v : ι → TangentSpace I x) :
    (∫ r in s..t, ∫ y, ∑ i ∈ J, (heatMetricDefect g s t (canonicalHeatScore g K s t x (v i))) r y
      ∂conjugateKernelMeasure g K t x r) =
      ∑ i ∈ J, canonicalHeatScoreMetricProduction g K s t x (v i) := by
  have he (r : ℝ) (hr : r ∈ Ioo s t) :
      (∫ y, ∑ i ∈ J, (heatMetricDefect g s t (canonicalHeatScore g K s t x (v i))) r y
        ∂conjugateKernelMeasure g K t x r) =
        ∑ i ∈ J, kernelEvolution g K r
          ((heatMetricDefect g s t (canonicalHeatScore g K s t x (v i))) r) t x := by
    let := hK.isProbabilityMeasure_conjugate (has.trans hr.1.le) hr.2.le htb x
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i hi
      exact (hK.kernelEvolution_eq_integral (has.trans hr.1.le) hr.2.le htb x _).symm
    · intro i hi
      have hc := (canonicalHeatScoreMetricDefect_contMDiffOn hK hg has hst htb x (v i)).continuousOn
      exact (hc.comp_continuous (continuous_const.prodMk continuous_id)
          (fun y => ⟨⟨hr.1.le, hr.2.le⟩, mem_univ y⟩)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
  rw [intervalIntegral.integral_congr_Ioo_of_le hst.le he,
    intervalIntegral.integral_finsetSum
      (fun i _ => (canonicalHeatScoreProduction_intervalIntegrable hK hg has hst htb x (v i)).2)]
  rfl

/-- Full unweighted Hessian and metric production estimates from the two trace budgets. -/
theorem canonicalHeatScoreProduction_sum_bounds (x : M) {ι : Type*}
    (J : Finset ι) (v : ι → TangentSpace I x) (hv : ∀ i ∈ J, (g t).inner x (v i) (v i) = 1)
    (δ ρ : ℝ)
    (hδ : (∑ i ∈ J, (1 - kernelFisherForm hK has hst htb x (v i) (v i))) ≤ δ)
    (hρ : (∑ i ∈ J, (canonicalHeatScoreDirichletForm hK hg has hst htb x (v i) (v i) -
      kernelFisherForm hK has hst htb x (v i) (v i))) ≤ ρ)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r) :
    2 * (∫ r in s..t, ∫ y, ∑ i ∈ J, canonicalHeatScoreHessianNormSq g K s t x (v i) r y
      ∂conjugateKernelMeasure g K t x r) ≤ δ + ρ ∧
    (∫ r in s..t, ∫ y, ∑ i ∈ J,
      heatMetricDefect g s t (canonicalHeatScore g K s t x (v i)) r y
      ∂conjugateKernelMeasure g K t x r) ≤ δ + ρ := by
  rw [canonicalHeatScoreHessianProduction_sum hK hg has hst htb,
    canonicalHeatScoreMetricProduction_sum hK hg has hst htb]
  have h := canonicalHeatScoreMixedProduction_sum_le hK hg has hst htb x J v hv δ ρ hδ hρ
  simp only [canonicalHeatScoreMixedProduction_self hK hg has hst htb,
    Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have hH := Finset.sum_nonneg (fun i (_ : i ∈ J) =>
    (canonicalHeatScoreProduction_nonneg hK hg has hst htb x (v i) hSR).1)
  have hB := Finset.sum_nonneg (fun i (_ : i ∈ J) =>
    (canonicalHeatScoreProduction_nonneg hK hg has hst htb x (v i) hSR).2)
  constructor <;> linarith

end RicciFlow.Bamler.Score
namespace RicciFlow.Bamler.Score
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
  (hS : IsSolutionOn S) {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel S.family.metric a b K)
  (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
  (hflow : Ioo s t ⊆ D.regular)
include hS hK has hst htb hflow

/-- On an actual Ricci flow the entire metric production is zero.
Only the open time slab needs the flow equation; endpoint derivatives remain within. -/
theorem canonicalHeatScoreMetricProduction_eq_zero (x : M) (v : TangentSpace I x) :
    canonicalHeatScoreMetricProduction S.family.metric K s t x v = 0 := by
  have he (r : ℝ) (hr : r ∈ Ioo s t) :
      kernelEvolution S.family.metric K r
        (heatMetricDefect S.family.metric s t
          (canonicalHeatScore S.family.metric K s t x v) r) t x = 0 := by
    rw [hK.kernelEvolution_eq_integral (has.trans hr.1.le) hr.2.le htb]
    have hz (y : M) : heatMetricDefect S.family.metric s t
        (canonicalHeatScore S.family.metric K s t x v) r y = 0 := by
      unfold heatMetricDefect
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
      have h := metricDerivAt S hS ⟨r, hflow hr⟩ y
        (gradientFun (S.family.metric r) (canonicalHeatScore S.family.metric K s t x v r) y)
        (gradientFun (S.family.metric r) (canonicalHeatScore S.family.metric K s t x v r) y)
      change HasDerivAt _ (-2 * metricRicciAt (S.family.metric r) y _) r at h
      rw [h.deriv, DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor]
      ring
    simp only [hz, integral_zero]
  unfold canonicalHeatScoreMetricProduction
  rw [intervalIntegral.integral_congr_Ioo_of_le hst.le he]
  simp

end RicciFlow.Bamler.Score
