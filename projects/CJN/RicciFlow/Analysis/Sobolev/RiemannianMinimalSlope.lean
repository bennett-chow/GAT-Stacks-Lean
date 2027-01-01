/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RiemannianCheegerEnergy
import RicciFlow.Analysis.Sobolev.MinimalRelaxedSlope

/-!
# Canonical relaxed slopes are actual Riemannian weak-gradient norms

Strong compact smooth approximation of the canonical scalar H1 completion
converges both in scalar L2 and in the actual metric-gradient L2 norm. The
reverse triangle inequality transfers this to scalar gradient norms. Smooth
slope identification and closedness produce an actual relaxed slope, and the
Riemannian energy identity forces it to be the unique energy-attaining slope.
Weak-gradient uniqueness makes the identification independent of the witness.
No properness, completeness or finite total volume is assumed.
-/

noncomputable section
open Set Metric Filter Bundle Manifold MeasureTheory
open scoped NNReal ENNReal Manifold ContDiff Topology BoundedContinuousFunction
  RealInnerProductSpace InnerProductSpace
namespace RicciFlow.Analysis.Sobolev
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
open RicciFlow.Analysis.Estimates
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.DivergenceTheorem Tensor0SBundle
open Analysis.Sobolev.IntrinsicLp Analysis.Sobolev.Chart
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem abs_metric_norm_sub_le (g : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    |Real.sqrt (g.inner x v v) - Real.sqrt (g.inner x w w)| ≤
      Real.sqrt (g.inner x (v-w) (v-w)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hnorm (z : TangentSpace I x) : ‖z‖ = Real.sqrt (g.inner x z z) :=
    norm_eq_sqrt_real_inner z
  rw [← hnorm, ← hnorm, ← hnorm]
  exact abs_norm_sub_norm_le v w

theorem cheegerEnergy_tensorH1ScalarLp_ne_top
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (u : TensorH1Compl g 0 0) :
    cheegerEnergy (riemannianVolumeMeasure I M g)
      (tensorH1ScalarLpNoncompact g u) ≠ (∞ : ℝ≥0∞) := by
  rw [cheegerEnergy_tensorH1ScalarLp_eq g hmetric u]
  exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top

theorem exists_weakGradient_minimalRelaxedSlope
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (u : TensorH1Compl g 0 0) :
    ∃ G : ∀ x : M, TangentSpace I x,
      HasWeakRiemannianGradLp g (tensorH1ScalarLpNoncompact g u) G ∧
      ∃ hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
        (riemannianVolumeMeasure I M g),
      minimalRelaxedSlope (tensorH1ScalarLpNoncompact g u)
        (cheegerEnergy_tensorH1ScalarLp_ne_top g hmetric u) =
        hGn.toLp (fun x => Real.sqrt (g.inner x (G x) (G x))) := by
  obtain ⟨G, hG, hGn, S, hS, hGlim⟩ := tensorH1_exists_weak_gradient_noncompact g u
  let μ := riemannianVolumeMeasure I M g
  let U := tensorH1ScalarLpNoncompact g u
  let f (n : ℕ) := TensorRSField.scalar0 (S n).toCcTensor.toSection
  have hf (n : ℕ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (f n) :=
    TensorRSField.scalar0_smooth (S n).toCcTensor.toSection
  have hc (n : ℕ) : HasCompactSupport (f n) :=
    SmoothCcTensor.hasCompactSupport_scalar0 g (S n).toCcTensor
  let N (n : ℕ) (x : M) := Real.sqrt (normGradSqFun g (f n) x)
  let W (x : M) := Real.sqrt (g.inner x (G x) (G x))
  have hN (n : ℕ) : MemLp (N n) 2 μ := memLp_metric_grad_of_compactSupport g (hf n) (hc n) 2
  let V (n : ℕ) := (hN n).toLp (N n)
  let Q := hGn.toLp W
  have hnormlim : Tendsto (fun n => eLpNorm (fun x => N n x - W x) 2 μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGlim (fun _ => bot_le)
    intro n
    apply eLpNorm_mono_ae ((hN n).aestronglyMeasurable.sub hGn.aestronglyMeasurable)
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact abs_metric_norm_sub_le g x (gradFun g (f n) x) (G x)
  have hVlim : Tendsto V atTop (𝓝 Q) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    have he (n : ℕ) : edist (V n) Q = eLpNorm (fun x => N n x - W x) 2 μ := by
      rw [Lp.edist_def]
      apply eLpNorm_congr_ae
      filter_upwards [(hN n).coeFn_toLp, hGn.coeFn_toLp] with x hx hy
      exact congrArg₂ (· - ·) hx hy
    simpa only [he] using hnormlim
  have hscalar := (tensorH1ScalarLpNoncompact g).continuous.continuousAt.tendsto.comp hS
  have hQ : IsRelaxedSlope μ U Q := by
    apply (isClosed_relaxedSlopePairs μ).mem_of_tendsto (hscalar.prodMk_nhds hVlim)
    apply Eventually.of_forall
    intro n
    apply subset_closure
    let F := ofCompactSupport (f n) (hf n).continuous (hc n)
    obtain ⟨K, _, hK⟩ := Geometry.exists_riemannian_lipschitz_of_contMDiff_of_hasCompactSupport
      g ((hf n).of_le (by simp)) (hc n)
    have hLip : LipschitzWith K F := fun x y => by
      change edist (f n x) (f n y) ≤ (K : ℝ≥0∞) * edist x y
      simpa only [hmetric] using hK x y
    have hfm : MemLp F 2 μ := SmoothCcTensor.memLp_scalar0 g (S n).toCcTensor 2
    refine ⟨F, K, hLip, hfm, ?_, ?_⟩
    · exact (tensorH1ScalarLpNoncompact_smooth g (S n)).symm
    · filter_upwards [(hN n).coeFn_toLp] with x hx
      change (asymptoticLipschitz (f n) x).toReal ≤ V n x
      rw [asymptoticLipschitz_eq_sqrt_normGradSq g hmetric (hf n),
        ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
      exact (show V n x = N n x from hx).symm.le
  have henergy : ‖tensorCovGradL2Compl g 0 0 u‖^2 = ∫ x, W x^2 ∂μ := by
    obtain ⟨G', hG', hGn', hE⟩ := tensorH1_exists_weak_gradient_energy_noncompact g u
    have heq := hG'.ae_eq_noncompact hG (Lp.memLp U) hGn' hGn
    rw [hE]
    apply integral_congr_ae
    filter_upwards [heq] with x hx
    rw [hx]
    exact (Real.sq_sqrt (metric_inner_self_nonneg g x (G x))).symm
  have hQnorm : ‖Q‖^2 = ∫ x, W x^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hGn.coeFn_toLp] with x hx
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, show Q x = W x from hx]
  refine ⟨G, hG, hGn, ?_⟩
  apply Eq.symm
  apply (minimalRelaxedSlope_eq_iff U (cheegerEnergy_tensorH1ScalarLp_ne_top g hmetric u) Q).mpr
  refine ⟨hQ, ?_⟩
  rw [cheegerEnergy_tensorH1ScalarLp_eq g hmetric u, henergy, hQnorm]


theorem minimalRelaxedSlope_tensorH1_ae_eq
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (u : TensorH1Compl g 0 0) {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g (tensorH1ScalarLpNoncompact g u) G)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g)) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      minimalRelaxedSlope (tensorH1ScalarLpNoncompact g u)
        (cheegerEnergy_tensorH1ScalarLp_ne_top g hmetric u) x =
          Real.sqrt (g.inner x (G x) (G x)) := by
  obtain ⟨G', hG', hGn', he⟩ := exists_weakGradient_minimalRelaxedSlope g hmetric u
  have hGG := hG'.ae_eq_noncompact hG (Lp.memLp (tensorH1ScalarLpNoncompact g u)) hGn' hGn
  rw [he]
  filter_upwards [hGn'.coeFn_toLp, hGG] with x hx hy
  exact hx.trans (by rw [hy])

end RicciFlow.Analysis.Sobolev
