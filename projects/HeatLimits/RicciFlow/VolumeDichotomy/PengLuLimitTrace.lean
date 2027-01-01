/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.PengLuPoleEstimate
import RicciFlow.VolumeDichotomy.ComparisonSignedErrorIntegral
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Signed compact tests of a local conjugate kernel limit -/

noncomputable section

open Set Filter Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space M] [T2Space N] [SigmaCompactSpace M]

local notation "I" => 𝓘(ℝ, E)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

omit [T2Space N] in
/-- At a fixed time the true volume ratios relative to the limit metric tend to one
pointwise and admit an eventual common compact bound in every dimension. -/
theorem InnerKernelComparison.volumeDensity_limit_and_bound
    {l h s : ℝ} {G : ℝ → SmoothRiemannianMetric I M}
    {g : ℕ → ℝ → SmoothRiemannianMetric I N} {Φ : ℕ → PartialDiffeomorph I I M N ∞}
    (cmp : InnerKernelComparison l h G g Φ) (hs : s ∈ Icc l h)
    {C : Set M} (hC : IsCompact C) (θ : ℕ → ℕ) (hθ : Tendsto θ atTop atTop) :
    (∀ x ∈ C, Tendsto (fun i => riemannianVolumeDensity (G s) (cmp.extensionMetric (θ i) s) x)
      atTop (𝓝 1)) ∧
    (∀ᶠ i in atTop, ∀ x ∈ C, riemannianVolumeDensity (G s) (cmp.extensionMetric (θ i) s) x ≤
      Real.sqrt ((2 : ℝ) ^ Module.finrank ℝ E)) := by
  let q := G s
  let gs := fun i => cmp.extensionMetric (θ i) s
  have hmetrics (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ x ∈ C,
      metricDerivNorm 0 (gs i) q cmp.reference x < ε := by
    filter_upwards [hθ.eventually (cmp.jets C hC 0 ε hε)] with i hi
    intro x hx
    exact (derivNorm_le_sup hC le_rfl (gs i) q cmp.reference hx).trans_lt (hi s hs)
  constructor
  · intro x hx
    apply tendsto_riemannianVolumeDensity_of_metricDerivNorm gs q cmp.reference x
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hmetrics ε hε] with i hi
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (show
      0 ≤ metricDerivNorm 0 (gs i) q cmp.reference x from Real.sqrt_nonneg _)] using hi x hx
  · obtain ⟨c, hc, hlow⟩ := metric_lower_on hC q cmp.reference
    filter_upwards [hmetrics c hc] with i hi
    intro x hx
    apply riemannianVolumeDensity_le_of_inner_le q (gs i) (by norm_num) x
    intro v
    have hnonneg := metric_inner_self_nonneg cmp.reference x v
    have hdiff := metricDifference_abs_le (gs i) q cmp.reference x v v
    rw [mul_assoc, Real.mul_self_sqrt hnonneg] at hdiff
    have hdiff' := hdiff.trans
      (mul_le_mul_of_nonneg_right (hi x hx).le hnonneg)
    linarith [le_abs_self ((gs i).inner x v v - q.inner x v v), hlow x hx v]

variable [CompactSpace N]

/-- Local uniform convergence of the raw kernel on a test's compact support gives
convergence of its signed expectations, using the actual comparison volume. -/
theorem InnerKernelComparison.tendsto_conjugate_integral_of_slice_uniform
    {l h s : ℝ} {G : ℝ → SmoothRiemannianMetric I M}
    {g : ℕ → ℝ → SmoothRiemannianMetric I N} {Φ : ℕ → PartialDiffeomorph I I M N ∞}
    (cmp : InnerKernelComparison l h G g Φ) (hs : s ∈ Ioo l h)
    (K : ℕ → KernelFunction N) (hK : ∀ j, IsEvolvingHeatKernel (g j) s h (K j))
    (p : M) (θ : ℕ → ℕ) (hθ : Tendsto θ atTop atTop)
    {k ψ : M → ℝ} (hk : Continuous k) (hψ : Continuous ψ) (hp : HasCompactSupport ψ)
    (hlim : TendstoUniformlyOn (fun i x => K (θ i) (Φ (θ i) p) h (Φ (θ i) x) s)
      k atTop (tsupport ψ)) :
    Tendsto (fun i => ∫ y, transportedScalar (Φ (θ i)) (fun _ => ψ) s y
      ∂conjugateKernelMeasure (g (θ i)) (K (θ i)) h (Φ (θ i) p) s)
      atTop (𝓝 (∫ x, ψ x * k x ∂riemannianVolumeMeasure I M (G s))) := by
  let C := tsupport ψ
  let v : ℝ → M → ℝ := fun _ => ψ
  let q := G s
  let μ := riemannianVolumeMeasure I M q
  let gs := fun i => cmp.extensionMetric (θ i) s
  let r := fun i x => K (θ i) (Φ (θ i) p) h (Φ (θ i) x) s
  let D := Real.sqrt ((2 : ℝ) ^ Module.finrank ℝ E)
  have hC : IsCompact C := hp
  have hzero : ∀ t ∈ (univ : Set ℝ), ∀ x, x ∉ C → v t x = 0 := by
    intro t _ x hx
    exact image_eq_zero_of_notMem_tsupport hx
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  let : IsFiniteMeasure (μ.restrict C) := isFiniteMeasure_restrict.mpr hC.measure_lt_top.ne
  obtain ⟨hρ, hρb⟩ := cmp.volumeDensity_limit_and_bound (Ioo_subset_Icc_self hs) hC θ hθ
  have hclosed (i : ℕ) : Continuous (fun y => K (θ i) (Φ (θ i) p) h y s) :=
    ((hK (θ i)).smooth.contMDiff_spatial le_rfl hs.2 le_rfl).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hagree := hθ.eventually (cmp.agrees C hC)
  obtain ⟨A, hA⟩ := hp.exists_bound_of_continuous hψ
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hk.continuousOn
  let f := fun i x => ψ x * r i x * riemannianVolumeDensity q (gs i) x
  have hfmeas : ∀ᶠ i in atTop, AEStronglyMeasurable (f i) (μ.restrict C) := by
    filter_upwards [hagree] with i hi
    obtain ⟨U, _, hCU, hUs, _⟩ := hi
    have hri : ContinuousOn (r i) C := (hclosed i).comp_continuousOn
      ((Φ (θ i)).contMDiffOn_toFun.continuousOn.mono (hCU.trans hUs))
    have hcont := (hψ.continuousOn.mul hri).mul
      (riemannianVolumeDensity_contMDiff q (gs i)).continuous.continuousOn
    exact hcont.aestronglyMeasurable_of_isCompact hC hC.measurableSet
  have hfbound : ∀ᶠ i in atTop, ∀ᵐ x ∂μ.restrict C, ‖f i x‖ ≤ max 0 A * (max 0 B + 1) * D := by
    filter_upwards [hρb, Metric.tendstoUniformlyOn_iff.mp hlim 1 zero_lt_one] with i hi hib
    filter_upwards [ae_restrict_mem hC.measurableSet (μ := μ)] with x hx
    have her : |r i x - k x| < 1 := by
      simpa only [Real.dist_eq, abs_sub_comm, r] using hib x hx
    have hb : |r i x| ≤ max 0 B + 1 := by
      have hb := (hB x hx).trans (le_max_right 0 B)
      rw [Real.norm_eq_abs] at hb
      have ht := abs_add_le (r i x - k x) (k x)
      rw [sub_add_cancel] at ht
      linarith
    have hapos : 0 ≤ max 0 A := le_max_left _ _
    have ha := (hA x).trans (le_max_right 0 A)
    rw [Real.norm_eq_abs] at ha
    have hρpos := (riemannianVolumeDensity_pos q (gs i) x).le
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hρpos]
    exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hapos) (hi x hx) hρpos
      (by positivity)
  have hflim : ∀ᵐ x ∂μ.restrict C, Tendsto (fun i => f i x) atTop (𝓝 (ψ x * k x)) := by
    filter_upwards [ae_restrict_mem hC.measurableSet (μ := μ)] with x hx
    simpa only [mul_one, f] using
      ((tendsto_const_nhds.mul (hlim.tendsto_at hx)).mul (hρ x hx))
  have hD := tendsto_integral_filter_of_dominated_convergence
    (fun _ => max 0 A * (max 0 B + 1) * D) hfmeas hfbound (integrable_const _) hflim
  have hfull : (∫ x in C, ψ x * k x ∂μ) = ∫ x, ψ x * k x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [show ψ x = 0 from hzero s (mem_univ s) x hx, zero_mul])
  rw [hfull] at hD
  apply hD.congr'
  filter_upwards [hagree] with i hi
  obtain ⟨U, hU, hCU, hUs, hin⟩ := hi
  have hCs := hCU.trans hUs
  let e := transportedScalar (Φ (θ i)) v s
  have he : Continuous e := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : y ∈ (Φ (θ i)).target
    · have hloc : ContinuousAt (ψ ∘ (Φ (θ i)).symm) y := hψ.continuousAt.comp
        (((Φ (θ i)).symm.contMDiffOn_toFun.continuousOn y hy).continuousAt
          ((Φ (θ i)).open_target.mem_nhds hy))
      exact hloc.congr_of_eventuallyEq (transportedScalar_eventuallyEq (Φ (θ i)) v hy s)
    · have hout : y ∉ Φ (θ i) '' C := by
        rintro ⟨x, hx, rfl⟩
        exact hy ((Φ (θ i)).map_source' (hCs hx))
      exact continuousAt_const.congr_of_eventuallyEq
        (transportedScalar_eventuallyEq_zero (Φ (θ i)) v hC hCs hzero (mem_univ s) hout)
  let ρ := fun y => Real.toNNReal (K (θ i) (Φ (θ i) p) h y s)
  have hρcont : Continuous ρ := continuous_real_toNNReal.comp (hclosed i)
  have hρval (y : N) : (ρ y : ℝ) = K (θ i) (Φ (θ i) p) h y s :=
    Real.coe_toNNReal _ ((hK (θ i)).positive s h le_rfl hs.2 le_rfl (Φ (θ i) p) y).le
  have hvol : conjugateKernelMeasure (g (θ i)) (K (θ i)) h (Φ (θ i) p) s =
      (riemannianVolumeMeasure I N (g (θ i) s)).withDensity (fun y => (ρ y : ℝ≥0∞)) :=
    conjugateKernelMeasure_of_lt (g (θ i)) (K (θ i)) hs.2 (Φ (θ i) p)
  let : IsProbabilityMeasure ((riemannianVolumeMeasure I N (g (θ i) s)).withDensity
      (fun y => (ρ y : ℝ≥0∞))) := hvol ▸
    (hK (θ i)).isProbabilityMeasure_conjugate le_rfl hs.2.le le_rfl (Φ (θ i) p)
  have htransfer := compact_kernel_error_integral_eq (Φ (θ i)) q (gs i) (g (θ i) s)
    ⟨U, hU⟩ hUs (hin s (Ioo_subset_Icc_self hs)) hC hCU ρ hρcont e he
    (fun y hy => transportedScalar_eq_zero (Φ (θ i)) v hzero (mem_univ s) hy)
  change (∫ x in C, f i x ∂μ) = ∫ y, e y
    ∂conjugateKernelMeasure (g (θ i)) (K (θ i)) h (Φ (θ i) p) s
  rw [hvol, htransfer]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hC.measurableSet (μ := μ)] with x hx
  rw [hρval, show e (Φ (θ i) x) = ψ x from transportedScalar_apply (Φ (θ i)) v (hCs hx) s]

/-- Once the raw subsequential limit is known at interior times, its terminal Dirac trace
on smooth compact tests follows from the uniform closed-source Laplacian estimate. -/
theorem InnerKernelComparison.tendsto_smooth_compact_test_at_pole
    {l h : ℝ} (hl : l < h) {G : ℝ → SmoothRiemannianMetric I M}
    {g : ℕ → ℝ → SmoothRiemannianMetric I N} {Φ : ℕ → PartialDiffeomorph I I M N ∞}
    (cmp : InnerKernelComparison l h G g Φ) (hG : IsRicciFlowOn G (Icc l h))
    (hg : ∀ j, IsRicciFlowOn (g j) (Icc l h)) (K : ℕ → KernelFunction N)
    (hK : ∀ j s, s ∈ Ioo l h → IsEvolvingHeatKernel (g j) s h (K j))
    (p : M) (θ : ℕ → ℕ) (hθ : Tendsto θ atTop atTop) {k : ℝ → M → ℝ}
    (hk : ∀ s ∈ Ioo l h, Continuous (k s))
    (hlim : ∀ s ∈ Ioo l h, ∀ C : Set M, IsCompact C →
      TendstoUniformlyOn (fun i x => K (θ i) (Φ (θ i) p) h (Φ (θ i) x) s) (k s) atTop C)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hp : HasCompactSupport ψ) :
    Tendsto (fun s => ∫ x, ψ x * k s x ∂riemannianVolumeMeasure I M (G s))
      (𝓝[<] h) (𝓝 (ψ p)) := by
  obtain ⟨A, hA, hclosed⟩ := cmp.eventually_conjugate_integral_sub_pole_le hl hG hg K hK p hψ hp
  let F := fun s => ∫ x, ψ x * k s x ∂riemannianVolumeMeasure I M (G s)
  have hbound (s : ℝ) (hs : s ∈ Ioo l h) : |F s - ψ p| ≤ A * (h - s) := by
    have him := cmp.tendsto_conjugate_integral_of_slice_uniform hs K (fun j => hK j s hs)
      p θ hθ (hk s hs) hψ.continuous hp (hlim s hs (tsupport ψ) hp)
    exact le_of_tendsto ((him.sub tendsto_const_nhds).abs) <|
      (hθ.eventually hclosed).mono fun i hi => hi s hs
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh : 0 < A + 1 := by linarith
  have hsmall : h - ε / (A + 1) < h := sub_lt_self _ (div_pos hε hh)
  filter_upwards [Ioo_mem_nhdsLT hl, Ioo_mem_nhdsLT hsmall] with s hs hsh
  rw [Real.dist_eq]
  calc
    _ ≤ A * (h - s) := hbound s hs
    _ ≤ (A + 1) * (h - s) := mul_le_mul_of_nonneg_right (by linarith) (sub_pos.mpr hs.2).le
    _ < ε := by
      have hh' : h - s < ε / (A + 1) := by linarith [hsh.1]
      exact (lt_div_iff₀' hh).mp hh'

end RicciFlow.VolumeDichotomy
