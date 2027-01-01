/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RicciFlowHeatTranslationDefectChildren
import RicciFlow.Analysis.Heat.Evolving.HeatTestVariance
import RicciFlow.Geometry.Curvature.RicciHessianCoercivity
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Equations.VolumeDensity
import DifferentialGeometry.Geometry.Connection.MetricTrace.Connection

/-! # The volume-rate pairing of a heat flow under Ricci flow

Proof of the child `RicciFlowHeatVolumeRatePairStatement`
(`RicciFlowHeatTranslationDefectChildren.lean`) of the time-translation defect estimate in
Bamler III, arXiv:2009.03243v2, proof of Theorem 15.60, TeX lines 5487–5496 (the scalar
term `∫ e u'' R dg`).

At the interior time `t`, `V = ½ tr ∂_t g = -R` (`volumeRateWithin_eq_half_traceTimeDerivMetric`,
`traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow`); `|u| ≤ F₀` (`kernelEvolution_abs_le`);
so `|∫ e V u dg_t| ≤ Λ F₀ ∫ K |R| dg_t`. With `k = K(p, T; ·, t)`, `∫ k dg_t = 1` (`mass`) and
`|R| ≤ ½ (λ R² + λ⁻¹)` for all `λ > 0` give `∫ k |R| ≤ √(∫ k R²)`; finally
`R² ≤ n |Ric|²` (`scalar_sq_le_dim_mul_normSq_ricci`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `m ≤ μ q / 2 + μ⁻¹ / 2` for all `μ > 0` forces `m² ≤ q` (`m, q ≥ 0`). -/
theorem rfhtd_sq_le_of_forall_pos {m q : ℝ} (hm0 : 0 ≤ m) (hq0 : 0 ≤ q)
    (h : ∀ μ : ℝ, 0 < μ → m ≤ μ * (q / 2) + μ⁻¹ * (1 / 2)) : m ^ 2 ≤ q := by
  have hmq : m ≤ Real.sqrt q := by
    refine (thm1550HHD_le_of_forall_pos (div_nonneg hq0 (by norm_num)) (by norm_num) h).trans
      (le_of_eq ?_)
    rw [mul_assoc, ← Real.sqrt_mul (div_nonneg hq0 (by norm_num)) (1 / 2),
      show q / 2 * (1 / 2) = q / 2 ^ 2 by ring,
      Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have := pow_le_pow_left₀ hm0 hmq 2
  rwa [Real.sq_sqrt hq0] at this

/-- Jensen for a probability weight: `(∫ k |h|)² ≤ ∫ k h²` when `k ≥ 0`, `∫ k = 1`. -/
theorem rfhtd_sq_weighted_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {k h : α → ℝ} (hk0 : ∀ x, 0 ≤ k x) (hk : Integrable k μ)
    (h1 : Integrable (fun x => k x * |h x|) μ) (h2 : Integrable (fun x => k x * h x ^ 2) μ)
    (hmass : ∫ x, k x ∂μ = 1) :
    (∫ x, k x * |h x| ∂μ) ^ 2 ≤ ∫ x, k x * h x ^ 2 ∂μ := by
  refine rfhtd_sq_le_of_forall_pos
    (integral_nonneg fun x => mul_nonneg (hk0 x) (abs_nonneg _))
    (integral_nonneg fun x => mul_nonneg (hk0 x) (sq_nonneg _)) fun μ' hμ' => ?_
  have hle : ∫ x, k x * |h x| ∂μ ≤
      ∫ x, (μ' / 2 * (k x * h x ^ 2) + μ'⁻¹ / 2 * k x) ∂μ := by
    refine integral_mono h1 ((h2.const_mul _).add (hk.const_mul _)) fun x => ?_
    have := rfhtd_abs_le_half (X := h x) hμ'
    have hkx := hk0 x
    nlinarith [mul_le_mul_of_nonneg_left this hkx]
  rw [integral_add (h2.const_mul _) (hk.const_mul _), integral_const_mul,
    integral_const_mul, hmass] at hle
  linarith

/-- For a Ricci flow, the volume rate at an interior time is `-R`. -/
theorem rfhtd_volumeRate_eq_neg_scalar {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {J : Set ℝ} {a T t : ℝ} (hRF : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hJ : Icc a T ⊆ J) (htI : t ∈ Ioo a T) (x : M) :
    volumeRateWithin g a T t x = -metricScalarAt (g t) x := by
  have hd : ∀ (z : M) (v w : TangentSpace 𝓘(ℝ, E) z), HasDerivAt
      (fun s => (g s).inner z v w) (-2 * ricciTensor (g t) z v w) t := fun z v w =>
    (hRF.equation t (hJ (Ioo_subset_Icc_self htI)) z v w).hasDerivAt
      (Filter.mem_of_superset (Icc_mem_nhds htI.1 htI.2) hJ)
  rw [volumeRateWithin_eq_half_traceTimeDerivMetric g htI x,
    traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g hd x]
  ring

/-- The scalar curvature of a slice of a locally smooth family is continuous. -/
theorem rfhtd_scalar_continuous {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {a T t : ℝ} (hg : MetricFamilyLocallySmoothOn g a T) (ht : t ∈ Icc a T) :
    Continuous fun x => metricScalarAt (g t) x := by
  have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => metricScalarAt (g p.1) p.2) (Icc a T ×ˢ univ) :=
    RicciFlow.Geometry.Operator.contMDiffOn_scalar_of_joint_metric_normed g hg.contMDiffOn
  have h2 : Continuous fun x : M => ((t, x) : ℝ × M) := continuous_const.prodMk continuous_id
  have h3 := h1.continuousOn.comp_continuous h2 fun x => ⟨ht, mem_univ x⟩
  simpa only [Function.comp_def] using h3

/-- `|Ric|²` of a smooth metric is continuous. -/
theorem rfhtd_ricciNormSq_continuous {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    Continuous fun x => normSq0S g x 2 (metricRicciAt g x) := by
  simpa only [metricRicci_apply] using
    (DifferentialGeometry.Tensor.RSTensor.normSq0S_smooth g (metricRicci g)).continuous

/-- The Ricci density is the kernel-weighted Bochner integral of `|Ric|²`. -/
theorem rfhtd_ricciDensity_eq [NeZero (Module.finrank ℝ E)] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
    {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {K : KernelFunction M} {a T t : ℝ}
    (hK : IsEvolvingHeatKernel g a T K) (hat : a ≤ t) (htT : t < T) (p : M) :
    rfhtdRicciDensity g K T p t = ENNReal.ofReal
      (∫ x, K p T x t * normSq0S (g t) x 2 (metricRicciAt (g t) x) ∂sliceVolume g t) := by
  have : BorelSpace M := ⟨rfl⟩
  have hAc : Continuous fun x => normSq0S (g t) x 2 (metricRicciAt (g t) x) :=
    rfhtd_ricciNormSq_continuous (g t)
  have hkpos : ∀ x, 0 < K p T x t := fun x => hK.positive t T hat htT le_rfl p x
  have hk : Integrable (fun x => K p T x t) (sliceVolume g t) :=
    (hK.integrableEarlier t T hat htT le_rfl p (fun _ => 1) continuous_const).congr
      (ae_of_all _ fun x => mul_one _)
  have hKm : AEMeasurable (fun x => ENNReal.ofReal (K p T x t)) (sliceVolume g t) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hk.aemeasurable
  rw [ofReal_integral_eq_lintegral_ofReal (hK.integrableEarlier t T hat htT le_rfl p _ hAc)
    (Eventually.of_forall fun x => mul_nonneg (hkpos x).le (normSq0S_nonneg _ _ _ _))]
  change ∫⁻ x, ENNReal.ofReal (normSq0S (g t) x 2 (metricRicciAt (g t) x))
    ∂conjugateKernelMeasure g K T p t = _
  rw [conjugateKernelMeasure_of_lt g K htT p,
    lintegral_withDensity_eq_lintegral_mul₀ hKm
      (g := fun x => ENNReal.ofReal (normSq0S (g t) x 2 (metricRicciAt (g t) x)))
      (ENNReal.measurable_ofReal.comp hAc.measurable).aemeasurable]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (hkpos x).le]

/-- **`RicciFlowHeatVolumeRatePairStatement` holds.** -/
theorem ricciFlowHeatVolumeRatePair : RicciFlowHeatVolumeRatePairStatement.{u} E := by
  intro _ M _ _ _ _ _ g J K a T p hRF hJ hK e f Λ F₀ σ t he hf hΛ haσ hσt htT hdom hF0
  have : BorelSpace M := ⟨rfl⟩
  have hg : MetricFamilyLocallySmoothOn g a T := thm1550HHD_metricSmooth hRF hJ
  have hat : a < t := haσ.trans_lt hσt
  have htI : t ∈ Ioo a T := ⟨hat, htT⟩
  have hVR : ∀ x, volumeRateWithin g a T t x = -metricScalarAt (g t) x :=
    rfhtd_volumeRate_eq_neg_scalar hRF hJ htI
  have hRc : Continuous fun x => metricScalarAt (g t) x :=
    rfhtd_scalar_continuous hg ⟨hat.le, htT.le⟩
  have hAc : Continuous fun x => normSq0S (g t) x 2 (metricRicciAt (g t) x) :=
    rfhtd_ricciNormSq_continuous (g t)
  -- the kernel weight `k = K(p, T; ·, t)`
  have hkpos : ∀ x, 0 < K p T x t := fun x => hK.positive t T hat.le htT le_rfl p x
  have hint : ∀ φ : M → ℝ, Continuous φ →
      Integrable (fun x => K p T x t * φ x) (sliceVolume g t) := fun φ hφ =>
    hK.integrableEarlier t T hat.le htT le_rfl p φ hφ
  have hk : Integrable (fun x => K p T x t) (sliceVolume g t) :=
    (hint (fun _ => 1) continuous_const).congr (ae_of_all _ fun x => mul_one _)
  have hmass : ∫ x, K p T x t ∂sliceVolume g t = 1 := hK.mass t T hat.le htT le_rfl p
  -- step 1: `|∫ e V u dg_t| ≤ Λ F₀ ∫ k |R| dg_t`
  have hu : ∀ x, |kernelEvolution g K σ f t x| ≤ F₀ := fun x =>
    kernelEvolution_abs_le hK haσ hσt.le htT.le hf hF0 x
  have h1 : |∫ x, e x * (volumeRateWithin g a T t x * kernelEvolution g K σ f t x)
      ∂sliceVolume g t| ≤
      Λ * F₀ * ∫ x, K p T x t * |metricScalarAt (g t) x| ∂sliceVolume g t := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hint _ hRc.abs).const_mul _)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, hVR x, abs_neg]
    have hΛk : 0 ≤ Λ * K p T x t := mul_nonneg hΛ (hkpos x).le
    calc |e x| * (|metricScalarAt (g t) x| * |kernelEvolution g K σ f t x|)
        ≤ (Λ * K p T x t) * (|metricScalarAt (g t) x| * F₀) :=
          mul_le_mul (hdom x) (mul_le_mul_of_nonneg_left (hu x) (abs_nonneg _))
            (by positivity) hΛk
      _ = Λ * F₀ * (K p T x t * |metricScalarAt (g t) x|) := by ring
  -- step 2: `(∫ k |R|)² ≤ ∫ k R²`
  have hm2 : (∫ x, K p T x t * |metricScalarAt (g t) x| ∂sliceVolume g t) ^ 2 ≤
      ∫ x, K p T x t * metricScalarAt (g t) x ^ 2 ∂sliceVolume g t :=
    rfhtd_sq_weighted_abs_le (fun x => (hkpos x).le) hk (hint _ hRc.abs) (hint _ (hRc.pow 2))
      hmass
  -- step 3: `∫ k R² ≤ n ∫ k |Ric|²`
  have hqr : ∫ x, K p T x t * metricScalarAt (g t) x ^ 2 ∂sliceVolume g t ≤
      (Module.finrank ℝ E : ℝ) *
        ∫ x, K p T x t * normSq0S (g t) x 2 (metricRicciAt (g t) x) ∂sliceVolume g t := by
    rw [← integral_const_mul]
    refine integral_mono (hint _ (hRc.pow 2)) ((hint _ hAc).const_mul _) fun x => ?_
    have := scalar_sq_le_dim_mul_normSq_ricci (g t) x
    have hkx := (hkpos x).le
    nlinarith [mul_le_mul_of_nonneg_left this hkx]
  -- step 4: assembly, the Ricci density being `∫ k |Ric|² dg_t`
  rw [rfhtd_ricciDensity_eq hK hat.le htT p, ← ENNReal.ofReal_mul (show (0 : ℝ) ≤
    Λ ^ 2 * F₀ ^ 2 * (Module.finrank ℝ E : ℝ) by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hA2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at hA2
  refine hA2.trans ?_
  calc _ = (Λ * F₀) ^ 2 * (∫ x, K p T x t * |metricScalarAt (g t) x| ∂sliceVolume g t) ^ 2 := by
        ring
    _ ≤ (Λ * F₀) ^ 2 * ((Module.finrank ℝ E : ℝ) *
          ∫ x, K p T x t * normSq0S (g t) x 2 (metricRicciAt (g t) x) ∂sliceVolume g t) :=
        mul_le_mul_of_nonneg_left (hm2.trans hqr) (sq_nonneg _)
    _ = _ := by ring

end RicciFlow.Bamler.Structure
