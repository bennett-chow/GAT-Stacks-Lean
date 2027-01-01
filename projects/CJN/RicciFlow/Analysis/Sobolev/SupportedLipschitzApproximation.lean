/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.ScalarH10OrderedTests
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.ScalarH10WeakGradient
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.CompactLipschitzStrongH1

/-! Support-preserving smooth H1 approximation of compact Lipschitz functions.
The construction passes through the actual closure of compact smooth tests in
the prescribed set. It retains the scalar and metric-gradient L2 limits, so
its quantitative form controls the actual Dirichlet energy. No regularity of
the support domain boundary is required. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.Analysis.Sobolev
open DifferentialGeometry Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
open Tensor0SBundle
open Geometry.Operator Geometry.Riemannian Analysis.Sobolev.IntrinsicLp Analysis.Sobolev.Chart
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem exists_scalarH10_of_bounded_tests
    (g : SmoothRiemannianMetric I M) (U : Set M)
    (S : ℕ → SmoothCcTensorH1 g 0 0) {C : ℝ}
    (hS : ∀ n, ‖smoothToTensorH1Compl g 0 0 (S n)‖ ≤ C)
    (hsupp : ∀ n, tsupport (TensorRSField.scalar0 (S n).toCcTensor.toSection) ⊆ U)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hlim : Tendsto (fun n => tensorH1ScalarLpNoncompact g
      (smoothToTensorH1Compl g 0 0 (S n))) atTop (𝓝 f)) :
    ∃ u : scalarH10 g U, tensorH1ScalarLpNoncompact g u = f := by
  let P := scalarH10 g U
  let J : P →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
    (tensorH1ScalarLpNoncompact g).comp P.subtypeL
  let V : ℕ → P := fun n => ⟨smoothToTensorH1Compl g 0 0 (S n),
    smooth_mem_scalarH10 g (hsupp n)⟩
  obtain ⟨u, hu, _, _⟩ := Analysis.InnerProductSpace.exists_preimage_of_bounded_graph_limit
    J (0 : P →L[ℝ] ℝ) V hS hlim (tendsto_const_nhds (x := (0 : ℝ))) (fun _ => by simp)
  exact ⟨u, hu⟩

/-- Compact Lipschitz functions that vanish outside a set belong to its actual
compact-test H1 zero closure. No boundary regularity of the set is needed. -/
theorem exists_scalarH10_of_compact_lipschitz_zero_off
    (g : SmoothRiemannianMetric I M) (U : Set M) {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hc : HasCompactSupport f) (hzero : ∀ x ∉ U, f x = 0) :
    ∃ u : scalarH10 g U,
      (tensorH1ScalarLpNoncompact g u : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] f := by
  obtain ⟨v, hv⟩ := exists_tensorH1_of_compact_lipschitz g hf hc
  have hfn : ∀ x y, edist (-f x) (-f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y := by
    intro x y
    simpa only [edist_neg_neg] using hf x y
  have hvn : (tensorH1ScalarLpNoncompact g (-v) : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      fun x => -f x := by
    rw [map_neg]
    filter_upwards [Lp.coeFn_neg (tensorH1ScalarLpNoncompact g v), hv] with x hx hy
    simp only [Pi.neg_apply, hx, hy]
  obtain ⟨Sp, Cp, hSp, hSps, _, hSplim⟩ := exists_scalarH10_lipschitz_datum_positive_tests
    g U hf hc (fun x hx => (hzero x hx).le) v hv 0
  obtain ⟨Sn, Cn, hSn, hSns, _, hSnlim⟩ := exists_scalarH10_lipschitz_datum_positive_tests
    g U hfn hc.neg (fun x hx => by rw [hzero x hx, neg_zero]) (-v) hvn 0
  simp only [Submodule.coe_zero, add_zero] at hSplim hSnlim
  obtain ⟨up, hup⟩ := exists_scalarH10_of_bounded_tests g U Sp hSp hSps _ hSplim
  obtain ⟨un, hun⟩ := exists_scalarH10_of_bounded_tests g U Sn hSn hSns _ hSnlim
  have hp : (tensorH1ScalarLpNoncompact g up : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      fun x => max (f x) 0 := by
    rw [hup]
    have hh := (LipschitzWith.id.max_const (0 : ℝ)).coeFn_compLp (max_self (0 : ℝ))
      (tensorH1ScalarLpNoncompact g v)
    filter_upwards [hh, hv] with x hx hy
    simpa only [Function.comp_def, id_eq, hy] using hx
  have hn : (tensorH1ScalarLpNoncompact g un : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      fun x => max (-f x) 0 := by
    rw [hun]
    have hh := (LipschitzWith.id.max_const (0 : ℝ)).coeFn_compLp (max_self (0 : ℝ))
      (tensorH1ScalarLpNoncompact g (-v))
    filter_upwards [hh, hvn] with x hx hy
    simpa only [Function.comp_def, id_eq, hy] using hx
  refine ⟨up - un, ?_⟩
  change (tensorH1ScalarLpNoncompact g ((up : TensorH1Compl g 0 0) - un) : M → ℝ) =ᵐ[_] f
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (tensorH1ScalarLpNoncompact g up)
    (tensorH1ScalarLpNoncompact g un), hp, hn] with x hx hxp hxn
  rw [hx, Pi.sub_apply, hxp, hxn]
  by_cases h : 0 ≤ f x
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right (le_of_not_ge h), max_eq_left (neg_nonneg.mpr (le_of_not_ge h)),
      zero_sub, neg_neg]

/-- Support-preserving strong smooth approximation of compact Lipschitz
functions, with the actual scalar and metric-gradient L2 errors tending to zero. -/
theorem exists_supported_smooth_strongH1_approx_of_compact_lipschitz
    (g : SmoothRiemannianMetric I M) (U : Set M) {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hc : HasCompactSupport f) (hzero : ∀ x ∉ U, f x = 0) :
    ∃ F : ℕ → M → ℝ, (∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (F n)) ∧
      (∀ n, HasCompactSupport (F n)) ∧ (∀ n, tsupport (F n) ⊆ U) ∧
      Tendsto (fun n => eLpNorm (fun x => F n x - f x) 2
        (riemannianVolumeMeasure I M g)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => Real.sqrt (g.inner x
        (gradFun g (F n) x - gradFun g f x) (gradFun g (F n) x - gradFun g f x))) 2
        (riemannianVolumeMeasure I M g)) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x, normGradSqFun g (F n) x ∂riemannianVolumeMeasure I M g)
        atTop (𝓝 (∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g)) := by
  obtain ⟨v, hv⟩ := exists_scalarH10_of_compact_lipschitz_zero_off g U hf hc hzero
  obtain ⟨G, hG, hGn, S, hsupp, hS, hlim⟩ :=
    scalarH10_exists_supported_weak_gradient g v v.property
  have hGf : HasWeakRiemannianGradLp g f G := by
    refine ⟨hG.1, fun X hX => ?_⟩
    rw [hG.pairing_eq X hX]
    congr 1
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hx]
  have hfm : MemLp f 2 (riemannianVolumeMeasure I M g) :=
    (Lp.memLp (tensorH1ScalarLpNoncompact g v)).ae_eq hv
  have heq : G =ᵐ[riemannianVolumeMeasure I M g] gradFun g f :=
    hGf.ae_eq_noncompact (weak_grad_of_lip_noncompact g hf) hfm hGn
      (memLp_metric_grad_compact_lipschitz g hf hc)
  let F (n : ℕ) := TensorRSField.scalar0 (S n).toCcTensor.toSection
  refine ⟨F, fun n => TensorRSField.scalar0_smooth (S n).toCcTensor.toSection,
    fun n => SmoothCcTensor.hasCompactSupport_scalar0 g (S n).toCcTensor, hsupp, ?_, ?_, ?_⟩
  · have hscalar := (tensorH1ScalarLpNoncompact g).continuous.continuousAt.tendsto.comp hS
    have he (n : ℕ) : eLpNorm (fun x => F n x - f x) 2
        (riemannianVolumeMeasure I M g) =
        edist (tensorH1ScalarLpNoncompact g (smoothToTensorH1Compl g 0 0 (S n)))
          (tensorH1ScalarLpNoncompact g v) := by
      rw [Lp.edist_def, tensorH1ScalarLpNoncompact_smooth]
      apply eLpNorm_congr_ae
      filter_upwards [MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g (S n).toCcTensor 2),
        hv] with x hx hy
      change F n x - f x = _ - _
      rw [hx, hy]
    simpa only [he, Function.comp_apply] using tendsto_iff_edist_tendsto_0.mp hscalar
  · convert hlim using 1
    funext n
    apply eLpNorm_congr_ae
    filter_upwards [heq] with x hx
    rw [hx]
  · have hderiv := (tensorCovGradL2Compl g 0 0).continuous.continuousAt.tendsto.comp hS
    have he (n : ℕ) : ‖tensorCovGradL2Compl g 0 0
        (smoothToTensorH1Compl g 0 0 (S n))‖ ^ 2 =
        ∫ x, normGradSqFun g (F n) x ∂riemannianVolumeMeasure I M g := by
      rw [tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe,
        UniformSpace.Completion.norm_coe, scalar_covGrad_norm_sq_energy_noncompact]
      rfl
    have hvE := tensorH1_compact_lipschitz_self_energy g hf hc v hv
    simpa only [Function.comp_apply, he, hvE] using hderiv.norm.pow 2


private theorem integral_sq_eq_eLpNorm_toReal_sq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ^ 2 ∂μ) = (eLpNorm f 2 μ).toReal ^ 2 := by
  rw [← Lp.norm_toLp f hf, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hf] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- A smooth approximation retains the prescribed support domain while making
both the scalar squared error and the increase of Dirichlet energy arbitrarily small. -/
theorem exists_supported_smooth_energy_approx_of_compact_lipschitz
    (g : SmoothRiemannianMetric I M) (U : Set M) {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hc : HasCompactSupport f) (hzero : ∀ x ∉ U, f x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ U ∧
      Integrable (fun x => (F x - f x) ^ 2) (riemannianVolumeMeasure I M g) ∧
      (∫ x, (F x - f x) ^ 2 ∂riemannianVolumeMeasure I M g) < ε ∧
      (∫ x, normGradSqFun g F x ∂riemannianVolumeMeasure I M g) <
        (∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g) + ε := by
  obtain ⟨F, hF, hFc, hFs, hL2, _, hE⟩ :=
    exists_supported_smooth_strongH1_approx_of_compact_lipschitz g U hf hc hzero
  obtain ⟨u, hu⟩ := exists_tensorH1_of_compact_lipschitz g hf hc
  have hfm : MemLp f 2 (riemannianVolumeMeasure I M g) :=
    (Lp.memLp (tensorH1ScalarLpNoncompact g u)).ae_eq hu
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hFm (n : ℕ) : MemLp (fun x => F n x - f x) 2
      (riemannianVolumeMeasure I M g) :=
    ((hF n).continuous.memLp_of_hasCompactSupport (hFc n)).sub hfm
  have hlim : Tendsto (fun n => ∫ x, (F n x - f x) ^ 2
      ∂riemannianVolumeMeasure I M g) atTop (𝓝 (0 : ℝ)) := by
    have h := ((ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞))).comp hL2).pow 2
    simpa only [Function.comp_apply, ← integral_sq_eq_eLpNorm_toReal_sq (hFm _),
      ENNReal.toReal_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0)] using h
  obtain ⟨n, hn, hEn⟩ := ((hlim.eventually (gt_mem_nhds hε)).and
    (hE.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)))).exists
  exact ⟨F n, hF n, hFc n, hFs n, (hFm n).integrable_sq, hn, hEn⟩

end RicciFlow.Analysis.Sobolev
