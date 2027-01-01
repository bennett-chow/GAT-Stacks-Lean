/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.L2.ScalarLift
import RicciFlow.Analysis.Integration.L2.ScalarCompletion
import RicciFlow.Analysis.Sobolev.ScalarTensorEnergy
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp.Basic
import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.H1Compl
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Actual scalar approximation in the native H¹ completion

Smooth compact approximants with vanishing actual scalar and metric-gradient L²
errors converge in the native rank-zero H¹ completion. Their limit has the given
scalar L² class and the exact coefficient-one metric energy.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian

private lemma raw_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma raw_norm_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f h : α → ℝ} (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) :
    ‖hf.toLp f - hh.toLp h‖ = (eLpNorm (fun x => f x - h x) 2 μ).toReal := by
  rw [← hf.toLp_sub hh, Lp.norm_toLp]
  rfl

private lemma raw_norm_mono {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f h : α → ℝ} (hf : MemLp f 2 μ) (hh : MemLp h 2 μ)
    (hfh : ∀ᵐ x ∂μ, |f x| ≤ h x) :
    ‖hf.toLp f‖ ≤ ‖hh.toLp h‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp, hfh] with x hx hy hxy
  rw [hx, hy, Real.norm_eq_abs, Real.norm_eq_abs]
  exact hxy.trans (le_abs_self _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private lemma metric_self_nonneg (g : SmoothRiemannianMetric I M)
    (x : M) (V : TangentSpace I x) : 0 ≤ g.inner x V V := by
  by_cases hV : V = 0
  · simp [hV]
  · exact (g.pos x V hV).le

private lemma metric_sub_triangle (g : SmoothRiemannianMetric I M)
    (x : M) (V W G : TangentSpace I x) :
    Real.sqrt (g.inner x (V - W) (V - W)) ≤
      Real.sqrt (g.inner x (V - G) (V - G)) +
        Real.sqrt (g.inner x (W - G) (W - G)) := by
  have h := sqrt_inner_add_le g x (V - G) (-(W - G))
  have heq : (V - G) + -(W - G) = V - W := by abel
  rw [heq] at h
  simpa only [map_neg, neg_apply, neg_neg] using h

private lemma metric_reverse_triangle (g : SmoothRiemannianMetric I M)
    (x : M) (V W : TangentSpace I x) :
    |Real.sqrt (g.inner x V V) - Real.sqrt (g.inner x W W)| ≤
      Real.sqrt (g.inner x (V - W) (V - W)) := by
  have hsym : Real.sqrt (g.inner x (W - V) (W - V)) =
      Real.sqrt (g.inner x (V - W) (V - W)) := by
    have heq : W - V = (-1 : ℝ) • (V - W) := by simp
    rw [heq, sqrt_inner_smul]
    norm_num
  have hV := sqrt_inner_add_le g x (V - W) W
  have hW := sqrt_inner_add_le g x (W - V) V
  rw [sub_add_cancel] at hV hW
  rw [hsym] at hW
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
private lemma smooth_memLp (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    MemLp f 2 (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  exact hf.continuous.memLp_of_hasCompactSupport hfc

private lemma smooth_metric_length_memLp (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    MemLp (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) 2
      (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  let Z := gradG g ⟨f, hf⟩
  have hcont : Continuous (fun x => Real.sqrt (g.inner x (Z x) (Z x))) :=
    Real.continuous_sqrt.comp (TangentBundle.continuous_g_inner_of_smooth_sections g Z Z)
  apply hcont.memLp_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hfc
  intro x hx
  by_contra hxnot
  have hzero : gradFun g f x = 0 := by
    by_contra hne
    exact hxnot (support_gradFun_subset g f hne)
  apply hx
  change Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) = 0
  rw [hzero]
  simp only [map_zero, Real.sqrt_zero]

private lemma metric_error_memLp
    {g : SmoothRiemannianMetric I M} {u f : M → ℝ}
    {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    MemLp (fun x => Real.sqrt (g.inner x (gradFun g f x - G x)
      (gradFun g f x - G x))) 2 (riemannianVolumeMeasure I M g) := by
  let Z := gradG g ⟨f, hf⟩
  have hZself : Continuous (fun x => g.inner x (Z x) (Z x)) :=
    TangentBundle.continuous_g_inner_of_smooth_sections g Z Z
  have hGself : AEStronglyMeasurable (fun x => g.inner x (G x) (G x))
      (riemannianVolumeMeasure I M g) := by
    refine (hGn.aestronglyMeasurable.pow 2).congr (Eventually.of_forall fun x => ?_)
    exact Real.sq_sqrt (metric_self_nonneg g x (G x))
  have hself : AEStronglyMeasurable (fun x => g.inner x (Z x - G x) (Z x - G x))
      (riemannianVolumeMeasure I M g) := by
    refine ((hZself.aestronglyMeasurable.add hGself).sub
      ((hG.pairing_aestronglyMeasurable Z).const_mul 2)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, map_sub, sub_apply]
    rw [g.symm x (Z x) (G x)]
    ring
  have hmeas := Real.continuous_sqrt.comp_aestronglyMeasurable hself
  apply ((smooth_metric_length_memLp g hf hfc).add hGn).mono' hmeas
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  change Real.sqrt (g.inner x (gradFun g f x - G x) (gradFun g f x - G x)) ≤ _
  have h := sqrt_inner_add_le g x (gradFun g f x) (-G x)
  simpa only [sub_eq_add_neg, map_neg, neg_apply, neg_neg, Pi.add_apply] using h

private lemma core_norm_sq_of_scalar_eq
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensorH1 g 0 0)
    {f : M → ℝ} (hSf : TensorRSField.scalar0 S.toCcTensor.toSection = f)
    (hf : MemLp f 2 (riemannianVolumeMeasure I M g))
    (hN : MemLp (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) 2
      (riemannianVolumeMeasure I M g)) :
    ‖smoothToTensorH1Compl g 0 0 S‖ ^ 2 = ‖hf.toLp f‖ ^ 2 +
      ‖hN.toLp (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)))‖ ^ 2 := by
  rw [smoothToTensorH1Compl_apply, UniformSpace.Completion.norm_coe,
    ← real_inner_self_eq_norm_sq, SmoothCcTensorH1.inner_eq_scalar0_energy, hSf,
    raw_norm_sq hf, raw_norm_sq hN]
  congr 1
  · apply integral_congr_ae
    exact Eventually.of_forall fun x => (pow_two (f x)).symm
  · apply integral_congr_ae
    exact Eventually.of_forall fun x =>
      (Real.sq_sqrt (metric_self_nonneg g x (gradFun g f x))).symm

private lemma core_distance_le_same_weak_errors
    {g : SmoothRiemannianMetric I M} {u f h : M → ℝ}
    {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hh : ContMDiff I 𝓘(ℝ) ∞ h) (hhc : HasCompactSupport h) :
    let Sf : SmoothCcTensorH1 g 0 0 := ⟨SmoothCcTensor.ofScalar g f hf hfc⟩
    let Sh : SmoothCcTensorH1 g 0 0 := ⟨SmoothCcTensor.ofScalar g h hh hhc⟩
    ‖smoothToTensorH1Compl g 0 0 Sf - smoothToTensorH1Compl g 0 0 Sh‖ ≤
      (eLpNorm (fun x => f x - u x) 2 (riemannianVolumeMeasure I M g)).toReal +
      (eLpNorm (fun x => h x - u x) 2 (riemannianVolumeMeasure I M g)).toReal +
      (eLpNorm (fun x => Real.sqrt (g.inner x (gradFun g f x - G x)
        (gradFun g f x - G x))) 2 (riemannianVolumeMeasure I M g)).toReal +
      (eLpNorm (fun x => Real.sqrt (g.inner x (gradFun g h x - G x)
        (gradFun g h x - G x))) 2 (riemannianVolumeMeasure I M g)).toReal := by
  dsimp only
  let μ := riemannianVolumeMeasure I M g
  let Sf : SmoothCcTensorH1 g 0 0 := ⟨SmoothCcTensor.ofScalar g f hf hfc⟩
  let Sh : SmoothCcTensorH1 g 0 0 := ⟨SmoothCcTensor.ofScalar g h hh hhc⟩
  let Df := fun x => Real.sqrt (g.inner x (gradFun g f x - G x) (gradFun g f x - G x))
  let Dh := fun x => Real.sqrt (g.inner x (gradFun g h x - G x) (gradFun g h x - G x))
  let Nfh := fun x => Real.sqrt (g.inner x
    (gradFun g (fun y => f y - h y) x) (gradFun g (fun y => f y - h y) x))
  have hfm : MemLp f 2 μ := smooth_memLp g hf hfc
  have hhm : MemLp h 2 μ := smooth_memLp g hh hhc
  have hDfm : MemLp Df 2 μ := metric_error_memLp hG hGn hf hfc
  have hDhm : MemLp Dh 2 μ := metric_error_memLp hG hGn hh hhc
  have hNm : MemLp Nfh 2 μ := smooth_metric_length_memLp g (hf.sub hh) (hfc.sub hhc)
  have hscalar : TensorRSField.scalar0 (Sf - Sh).toCcTensor.toSection =
      fun x => f x - h x := by
    simp only [SmoothCcTensorH1.toCcTensor_sub, SmoothCcTensor.toSection_sub,
      TensorRSField.scalar0_sub, Sf, Sh, SmoothCcTensor.scalar0_ofScalar]
    rfl
  have henergy := core_norm_sq_of_scalar_eq g (Sf - Sh) hscalar (hfm.sub hhm) hNm
  rw [map_sub] at henergy
  change _ = ‖(hfm.sub hhm).toLp (f - h)‖ ^ 2 + ‖hNm.toLp Nfh‖ ^ 2 at henergy
  have hscalar_bound : ‖(hfm.sub hhm).toLp (f - h)‖ ≤
      ‖(hfm.sub hu).toLp (f - u)‖ + ‖(hhm.sub hu).toLp (h - u)‖ := by
    rw [hfm.toLp_sub hhm, hfm.toLp_sub hu, hhm.toLp_sub hu]
    have heq : hfm.toLp f - hhm.toLp h =
        (hfm.toLp f - hu.toLp u) - (hhm.toLp h - hu.toLp u) := by abel
    rw [heq]
    exact norm_sub_le _ _
  have hmetric_bound : ‖hNm.toLp Nfh‖ ≤ ‖hDfm.toLp Df‖ + ‖hDhm.toLp Dh‖ := by
    calc
      _ ≤ ‖(hDfm.add hDhm).toLp (Df + Dh)‖ := by
        apply raw_norm_mono
        filter_upwards with x
        change |Real.sqrt (g.inner x (gradFun g (fun y => f y - h y) x)
          (gradFun g (fun y => f y - h y) x))| ≤ Df x + Dh x
        rw [abs_of_nonneg (Real.sqrt_nonneg _),
          gradFun_sub g (hf.mdifferentiable (by simp) x) (hh.mdifferentiable (by simp) x)]
        exact metric_sub_triangle g x (gradFun g f x) (gradFun g h x) (G x)
      _ = ‖hDfm.toLp Df + hDhm.toLp Dh‖ := by rw [hDfm.toLp_add hDhm]
      _ ≤ _ := norm_add_le _ _
  have hsum : ‖smoothToTensorH1Compl g 0 0 Sf - smoothToTensorH1Compl g 0 0 Sh‖ ≤
      ‖(hfm.sub hu).toLp (f - u)‖ + ‖(hhm.sub hu).toLp (h - u)‖ +
      ‖hDfm.toLp Df‖ + ‖hDhm.toLp Dh‖ := by
    have hs1 := sq_le_sq₀ (norm_nonneg ((hfm.sub hhm).toLp (f - h)))
      (add_nonneg (norm_nonneg ((hfm.sub hu).toLp (f - u)))
        (norm_nonneg ((hhm.sub hu).toLp (h - u))))
    have hs2 := sq_le_sq₀ (norm_nonneg (hNm.toLp Nfh))
      (add_nonneg (norm_nonneg (hDfm.toLp Df)) (norm_nonneg (hDhm.toLp Dh)))
    have hsq1 := hs1.mpr hscalar_bound
    have hsq2 := hs2.mpr hmetric_bound
    have hnonneg : 0 ≤
        (‖(hfm.sub hu).toLp (f - u)‖ + ‖(hhm.sub hu).toLp (h - u)‖) *
        (‖hDfm.toLp Df‖ + ‖hDhm.toLp Dh‖) :=
      mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    apply (sq_le_sq₀ (norm_nonneg _)
      (by positivity : 0 ≤ ‖(hfm.sub hu).toLp (f - u)‖ +
        ‖(hhm.sub hu).toLp (h - u)‖ + ‖hDfm.toLp Df‖ + ‖hDhm.toLp Dh‖)).mp
    nlinarith [henergy]
  simpa only [Lp.norm_toLp, Pi.sub_def, Df, Dh, μ, Sf, Sh] using hsum

private lemma canonical_lifts_cauchy_of_metricL2_approx
    {g : SmoothRiemannianMetric I M} {u : M → ℝ}
    {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (v : ℕ → M → ℝ)
    (hv : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (v n) ∧ HasCompactSupport (v n))
    (hscalar : Tendsto (fun n => eLpNorm (fun x => v n x - u x) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0))
    (hmetric : Tendsto (fun n => eLpNorm (fun x => Real.sqrt
      (g.inner x (gradFun g (v n) x - G x) (gradFun g (v n) x - G x))) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0)) :
    CauchySeq (fun n => smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (v n) (hv n).1 (hv n).2⟩ : SmoothCcTensorH1 g 0 0)) := by
  let μ := riemannianVolumeMeasure I M g
  let a := fun n => (eLpNorm (fun x => v n x - u x) 2 μ).toReal
  let b := fun n => (eLpNorm (fun x => Real.sqrt
    (g.inner x (gradFun g (v n) x - G x) (gradFun g (v n) x - G x))) 2 μ).toReal
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [a, μ, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞))).comp hscalar
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa only [b, μ, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞))).comp hmetric
  have hsum : Tendsto (fun n => a n + b n) atTop (𝓝 0) := by
    simpa using ha.add hb
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hsmall : ∀ᶠ n in atTop, a n + b n < ε / 2 :=
    hsum.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  refine ⟨N, ?_⟩
  intro n hn m hm
  rw [dist_eq_norm]
  have hbound := core_distance_le_same_weak_errors hG hu hGn
    (hv n).1 (hv n).2 (hv m).1 (hv m).2
  change _ ≤ a n + a m + b n + b m at hbound
  exact hbound.trans_lt (by linarith [hN n hn, hN m hm])

private lemma raw_toLp_tendsto_of_error
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {u : α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hu : MemLp u 2 μ)
    (herr : Tendsto (fun n => eLpNorm (fun x => f n x - u x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hu.toLp u)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [raw_norm_sub, Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞))).comp herr

/-- A supplied smooth compact approximation in actual scalar and metric-gradient L²
converges in the native H¹ completion, with its original scalar class and exact energy. -/
theorem HasWeakRiemannianGradLp.exists_tendsto_tensorH1Compl_of_metricL2_approx
    {g : SmoothRiemannianMetric I M} {u : M → ℝ}
    {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (v : ℕ → M → ℝ)
    (hv : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (v n) ∧ HasCompactSupport (v n))
    (hscalar : Tendsto (fun n => eLpNorm (fun x => v n x - u x) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0))
    (hmetric : Tendsto (fun n => eLpNorm (fun x => Real.sqrt
      (g.inner x (gradFun g (v n) x - G x) (gradFun g (v n) x - G x))) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0)) :
    let S : ℕ → SmoothCcTensorH1 g 0 0 := fun n =>
      ⟨SmoothCcTensor.ofScalar g (v n) (hv n).1 (hv n).2⟩
    ∃ a : TensorH1Compl g 0 0,
      Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 a) ∧
      tensor00ScalarL2Isometry g (TensorH1ComplToTensorL2 g 0 0 a) = hu.toLp u ∧
      Integrable (fun x => g.inner x (G x) (G x)) (riemannianVolumeMeasure I M g) ∧
      ‖a‖ ^ 2 = ‖hu.toLp u‖ ^ 2 +
        ∫ x, g.inner x (G x) (G x) ∂riemannianVolumeMeasure I M g := by
  classical
  dsimp only
  let μ := riemannianVolumeMeasure I M g
  let S : ℕ → SmoothCcTensorH1 g 0 0 := fun n =>
    ⟨SmoothCcTensor.ofScalar g (v n) (hv n).1 (hv n).2⟩
  let A := fun n => smoothToTensorH1Compl g 0 0 (S n)
  let N := fun x => Real.sqrt (g.inner x (G x) (G x))
  let Nv := fun n x => Real.sqrt (g.inner x (gradFun g (v n) x) (gradFun g (v n) x))
  let D := fun n x => Real.sqrt
    (g.inner x (gradFun g (v n) x - G x) (gradFun g (v n) x - G x))
  have hvm (n : ℕ) : MemLp (v n) 2 μ := smooth_memLp g (hv n).1 (hv n).2
  have hNm (n : ℕ) : MemLp (Nv n) 2 μ := smooth_metric_length_memLp g (hv n).1 (hv n).2
  have hDm (n : ℕ) : MemLp (D n) 2 μ := metric_error_memLp hG hGn (hv n).1 (hv n).2
  have hGG : Integrable (fun x => g.inner x (G x) (G x)) μ := by
    refine hGn.integrable_sq.congr (Eventually.of_forall fun x => ?_)
    exact Real.sq_sqrt (metric_self_nonneg g x (G x))
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
    (canonical_lifts_cauchy_of_metricL2_approx hG hu hGn v hv hscalar hmetric)
  change Tendsto A atTop (𝓝 a) at ha
  have hvLp : Tendsto (fun n => (hvm n).toLp (v n)) atTop (𝓝 (hu.toLp u)) :=
    raw_toLp_tendsto_of_error hvm hu hscalar
  let P := (tensor00ScalarL2Isometry g).toContinuousLinearMap.comp
    (TensorH1ComplToTensorL2 g 0 0)
  have hPA (n : ℕ) : P (A n) = (hvm n).toLp (v n) := by
    change tensor00ScalarL2Isometry g
      (TensorH1ComplToTensorL2 g 0 0 (smoothToTensorH1Compl g 0 0 (S n))) = _
    rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe]
    change tensor00ScalarL2Isometry g (SmoothCcTensor.toL2 (S n).toCcTensor) = _
    rw [tensor00ScalarL2Isometry_toL2]
    apply MemLp.toLp_congr
    exact Eventually.of_forall fun x => congrFun
      (SmoothCcTensor.scalar0_ofScalar g (v n) (hv n).1 (hv n).2) x
  have hP : P a = hu.toLp u := by
    apply tendsto_nhds_unique (P.continuous.tendsto a |>.comp ha)
    exact hvLp.congr' (Eventually.of_forall fun n => (hPA n).symm)
  have hNLp : Tendsto (fun n => (hNm n).toLp (Nv n)) atTop (𝓝 (hGn.toLp N)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hb : Tendsto (fun n => (eLpNorm (D n) 2 μ).toReal) atTop (𝓝 0) := by
      simpa only [D, μ, Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞))).comp hmetric
    apply squeeze_zero (fun n => norm_nonneg _) ?_ hb
    intro n
    rw [← (hNm n).toLp_sub hGn]
    have hbound := raw_norm_mono ((hNm n).sub hGn) (hDm n)
      (Eventually.of_forall fun x => metric_reverse_triangle g x (gradFun g (v n) x) (G x))
    simpa only [Lp.norm_toLp] using hbound
  have henergy (n : ℕ) : ‖A n‖ ^ 2 = ‖(hvm n).toLp (v n)‖ ^ 2 +
      ‖(hNm n).toLp (Nv n)‖ ^ 2 := by
    apply core_norm_sq_of_scalar_eq g (S n) _ (hvm n) (hNm n)
    exact SmoothCcTensor.scalar0_ofScalar g (v n) (hv n).1 (hv n).2
  have hnorm : ‖a‖ ^ 2 = ‖hu.toLp u‖ ^ 2 + ‖hGn.toLp N‖ ^ 2 :=
    tendsto_nhds_unique (ha.norm.pow 2)
      (((hvLp.norm.pow 2).add (hNLp.norm.pow 2)).congr'
        (Eventually.of_forall fun n => (henergy n).symm))
  have hNint : (∫ x, N x ^ 2 ∂μ) = ∫ x, g.inner x (G x) (G x) ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => Real.sq_sqrt (metric_self_nonneg g x (G x))
  rw [raw_norm_sq hGn, hNint] at hnorm
  exact ⟨a, ha, hP, hGG, hnorm⟩

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
