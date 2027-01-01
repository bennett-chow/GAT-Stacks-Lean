/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.SupportedLipschitzApproximation

/-! Support-preserving smooth approximation with localized energy convergence.
The same sequence recovers the energy on every observation set. Consequently
a larger support buffer may be retained independently of the volume observation,
without imposing zero boundary values on the observation domain. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.Analysis.Sobolev
open DifferentialGeometry Analysis.Parabolic.TensorSpectral Integral.Measure Geometry.Operator
open Geometry.Riemannian Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem abs_sqrt_metric_sub_le (g : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    |Real.sqrt (g.inner x v v) - Real.sqrt (g.inner x w w)| ≤
      Real.sqrt (g.inner x (v - w) (v - w)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hnorm (z : TangentSpace I x) : ‖z‖ = Real.sqrt (g.inner x z z) :=
    norm_eq_sqrt_real_inner z
  rw [← hnorm, ← hnorm, ← hnorm]
  exact abs_norm_sub_norm_le v w

/-- One support-preserving smooth sequence recovers energy on every observation
set. The observation set is independent of the prescribed support domain. -/
theorem exists_supported_smooth_approx_with_local_energy
    (g : SmoothRiemannianMetric I M) (U : Set M) {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hc : HasCompactSupport f) (hzero : ∀ x ∉ U, f x = 0) :
    ∃ F : ℕ → M → ℝ, (∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (F n)) ∧
      (∀ n, HasCompactSupport (F n)) ∧ (∀ n, tsupport (F n) ⊆ U) ∧
      (∀ n, Integrable (fun x => (F n x - f x) ^ 2) (riemannianVolumeMeasure I M g)) ∧
      Tendsto (fun n => ∫ x, (F n x - f x) ^ 2 ∂riemannianVolumeMeasure I M g)
        atTop (𝓝 0) ∧
      (∀ n, Integrable (normGradSqFun g (F n)) (riemannianVolumeMeasure I M g)) ∧
      ∀ V : Set M,
        Tendsto (fun n => ∫ x in V, normGradSqFun g (F n) x ∂riemannianVolumeMeasure I M g)
          atTop (𝓝 (∫ x in V, normGradSqFun g f x ∂riemannianVolumeMeasure I M g)) := by
  obtain ⟨F, hF, hFc, hFs, hL2, hG2, _⟩ :=
    exists_supported_smooth_strongH1_approx_of_compact_lipschitz g U hf hc hzero
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  obtain ⟨u, hu⟩ := exists_tensorH1_of_compact_lipschitz g hf hc
  have hfm : MemLp f 2 μ := (Lp.memLp (tensorH1ScalarLpNoncompact g u)).ae_eq hu
  have hFm (n : ℕ) : MemLp (F n) 2 μ :=
    (hF n).continuous.memLp_of_hasCompactSupport (hFc n)
  have hei (n : ℕ) : MemLp (fun x => F n x - f x) 2 μ := (hFm n).sub hfm
  have helim : Tendsto (fun n => ∫ x, (F n x - f x) ^ 2 ∂μ) atTop (𝓝 (0 : ℝ)) := by
    have he := Analysis.Integration.tendsto_integral_sq_of_eLpNorm_two
      hei (show MemLp (fun _ : M => (0 : ℝ)) 2 μ from MemLp.zero')
      (by simpa only [sub_zero] using hL2)
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero] using he
  have hGi (n : ℕ) : Integrable (normGradSqFun g (F n)) μ :=
    (normGradSqFun_contMDiff g (hF n)).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_normGradSqFun g (hFc n))
  let N (n : ℕ) (x : M) := Real.sqrt (normGradSqFun g (F n) x)
  let W (x : M) := Real.sqrt (normGradSqFun g f x)
  have hN (n : ℕ) : MemLp (N n) 2 μ :=
    memLp_metric_grad_of_compactSupport g (hF n) (hFc n) 2
  have hW : MemLp W 2 μ := memLp_metric_grad_compact_lipschitz g hf hc
  have hlim : Tendsto (fun n => eLpNorm (fun x => N n x - W x) 2 μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG2 (fun _ => bot_le)
    intro n
    apply eLpNorm_mono_ae ((hN n).aestronglyMeasurable.sub hW.aestronglyMeasurable)
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact abs_sqrt_metric_sub_le g x (gradFun g (F n) x) (gradFun g f x)
  refine ⟨F, hF, hFc, hFs, fun n => (hei n).integrable_sq, helim, hGi, ?_⟩
  intro V
  have hVlim : Tendsto (fun n => eLpNorm (fun x => N n x - W x) 2 (μ.restrict V))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
      (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hE := Analysis.Integration.tendsto_integral_sq_of_eLpNorm_two
    (fun n => (hN n).restrict V) (hW.restrict V) hVlim
  simpa only [N, W, Real.sq_sqrt (normGradSqFun_nonneg g _ _)] using hE


/-- A larger support domain may be kept while recovering energy on a different
volume observation. This does not impose zero boundary values on the observation. -/
theorem exists_supported_smooth_approx_on_volume_observation
    (g : SmoothRiemannianMetric I M) (U V D : Set M) (hD : MeasurableSet D)
    (σ : Measure D) (c : ℝ≥0)
    (hσ : σ.map Subtype.val = c • (riemannianVolumeMeasure I M g).restrict V)
    {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hc : HasCompactSupport f) (hsupp : tsupport f ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ U ∧
      Integrable (fun x : D => F x ^ 2) σ ∧
      Integrable (fun x : D => (F x - f x) ^ 2) σ ∧
      (∫ x : D, (F x - f x) ^ 2 ∂σ) < ε ∧
      Integrable (fun x : D => normGradSqFun g F x) σ ∧
      |(∫ x : D, normGradSqFun g F x ∂σ) - (∫ x : D, normGradSqFun g f x ∂σ)| < ε := by
  let μ := riemannianVolumeMeasure I M g
  let α : ℝ := ε / ((c : ℝ) + 1)
  have hα : 0 < α := div_pos hε (by positivity)
  have hαc : (c : ℝ) * α < ε := by
    have he : α * ((c : ℝ) + 1) = ε := div_mul_cancel₀ ε (by positivity)
    nlinarith only [he, hα]
  obtain ⟨F, hF, hFc, hFs, hei, helim, hEi, hElim⟩ :=
    exists_supported_smooth_approx_with_local_energy g U hf hc
      (fun x hx => image_eq_zero_of_notMem_tsupport (fun hh => hx (hsupp hh)))
  have hE : ∀ᶠ n in atTop,
      |(∫ x in V, normGradSqFun g (F n) x ∂μ) - ∫ x in V, normGradSqFun g f x ∂μ| < α := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hElim V) α hα
  obtain ⟨n, hn, hEn⟩ := ((helim.eventually (gt_mem_nhds hα)).and hE).exists
  have hInt (a : M → ℝ) : (∫ x : D, a x ∂σ) = (c : ℝ) * ∫ x in V, a x ∂μ := by
    rw [← (MeasurableEmbedding.subtype_coe hD).integral_map, hσ, integral_smul_nnreal_measure]
    rfl
  have hComp (a : M → ℝ) (ha : Integrable a μ) : Integrable (fun x : D => a x) σ := by
    apply (MeasurableEmbedding.subtype_coe hD).integrable_map_iff.mp
    rw [hσ]
    exact ha.restrict.smul_measure_nnreal
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hFi : Integrable (fun x => F n x ^ 2) μ :=
    ((hF n).continuous.memLp_of_hasCompactSupport (hFc n) (p := 2) (μ := μ)).integrable_sq
  refine ⟨F n, hF n, hFc n, hFs n, hComp _ hFi, hComp _ (hei n), ?_, hComp _ (hEi n), ?_⟩
  · rw [hInt (fun x => (F n x - f x) ^ 2)]
    have hle := integral_mono_measure (Measure.restrict_le_self (μ := μ) (s := V))
      (Eventually.of_forall fun x => sq_nonneg (F n x - f x)) (hei n)
    exact (mul_le_mul_of_nonneg_left (hle.trans hn.le) c.coe_nonneg).trans_lt hαc
  · rw [hInt (normGradSqFun g (F n)), hInt (normGradSqFun g f),
      ← mul_sub, abs_mul, abs_of_nonneg c.coe_nonneg]
    exact (mul_le_mul_of_nonneg_left hEn.le c.coe_nonneg).trans_lt hαc

end RicciFlow.Analysis.Sobolev
