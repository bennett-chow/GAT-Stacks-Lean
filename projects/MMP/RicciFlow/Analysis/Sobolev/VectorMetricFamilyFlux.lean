/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorMetricFamilyForms
import RicciFlow.Geometry.Flow.RicciFlow.VectorGalerkinDualTime
import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Actual Ricci-minus-energy flux on the native moving vector domain -/
noncomputable section
open DifferentialGeometry.Analysis.Spectral
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
private lemma bilin_difference_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) {L : ℝ}
    (hb : ∀ a b, |B a b| ≤ L * ‖a‖ * ‖b‖) (a b c d : V) :
    |B a b - B c d| ≤ L * ‖a - c‖ * ‖b‖ + L * ‖c‖ * ‖b - d‖ := by
  have he : B a b - B c d = B (a - c) b + B c (b - d) := by simp
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (hb _ _) (hb _ _))

private lemma continuous_bilin_of_dense {P V : Type*} [TopologicalSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (B : P → V →L[ℝ] V →L[ℝ] ℝ)
    {L : ℝ} (hb : ∀ t a b, |B t a b| ≤ L * ‖a‖ * ‖b‖)
    {s : Set V} (hs : Dense s)
    (hc : ∀ a ∈ s, ∀ b ∈ s, Continuous (fun t => B t a b)) :
    Continuous (fun p : P × (V × V) => B p.1 p.2.1 p.2.2) := by
  have hfixed (a b : V) : Continuous (fun t => B t a b) := by
    obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp ((hs.prod hs) (a, b))
    have ha := (continuous_fst.tendsto (a, b)).comp hlim
    have hd := (continuous_snd.tendsto (a, b)).comp hlim
    have herror : Tendsto (fun n => L * ‖(x n).1 - a‖ * ‖(x n).2‖ +
        L * ‖a‖ * ‖(x n).2 - b‖) atTop (𝓝 0) := by
      simpa using ((((tendsto_const_nhds (x := L)).mul
        (ha.sub (tendsto_const_nhds (x := a))).norm).mul hd.norm).add
        ((tendsto_const_nhds (x := L * ‖a‖)).mul
          (hd.sub (tendsto_const_nhds (x := b))).norm))
    have hu : TendstoUniformly (fun n t => B t (x n).1 (x n).2) (fun t => B t a b) atTop := by
      apply Metric.tendstoUniformly_iff.mpr
      intro ε hε
      filter_upwards [herror.eventually (gt_mem_nhds hε)] with n hn t
      rw [Real.dist_eq, abs_sub_comm]
      exact (bilin_difference_bound (B t) (hb t) _ _ _ _).trans_lt hn
    exact hu.continuous (Eventually.of_forall fun n => hc _ (hx n).1 _ (hx n).2).frequently
  apply continuous_iff_continuousAt.mpr
  intro p
  have herror : Tendsto (fun q : P × (V × V) =>
      L * ‖q.2.1 - p.2.1‖ * ‖q.2.2‖ + L * ‖p.2.1‖ * ‖q.2.2 - p.2.2‖)
      (𝓝 p) (𝓝 0) := by
    have hc' : Continuous (fun q : P × (V × V) =>
        L * ‖q.2.1 - p.2.1‖ * ‖q.2.2‖ + L * ‖p.2.1‖ * ‖q.2.2 - p.2.2‖) := by fun_prop
    simpa using hc'.continuousAt.tendsto (x := p)
  have hd : Tendsto (fun q : P × (V × V) => B q.1 q.2.1 q.2.2 - B q.1 p.2.1 p.2.2)
      (𝓝 p) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun q => norm_nonneg _)
      (fun q => by simpa only [Real.norm_eq_abs] using
        bilin_difference_bound (B q.1) (hb q.1) q.2.1 q.2.2 p.2.1 p.2.2) herror
  have ht := ((hfixed p.2.1 p.2.2).comp continuous_fst).continuousAt.tendsto (x := p)
  change Tendsto _ (𝓝 p) (𝓝 _)
  simpa using hd.add ht

private lemma lp_square {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {μ : Measure α} (f : Lp V 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private lemma integral_norm_mul {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {μ : Measure α} (f h : Lp V 2 μ) :
    (∫ x, ‖f x‖ * ‖h x‖ ∂μ) ≤ ‖f‖ * ‖h‖ := by
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp (fun x => f x) (ENNReal.ofReal 2) μ by simpa using Lp.memLp f)
    (show MemLp (fun x => h x) (ENNReal.ofReal 2) μ by simpa using Lp.memLp h)
  have hroot (r : ℝ) (hr : 0 ≤ r) : (r ^ 2) ^ ((2 : ℝ)⁻¹) = r := by
    rw [show (2 : ℝ)⁻¹ = (1/2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq hr]
  simpa only [Real.rpow_two, one_div, lp_square,
    hroot _ (norm_nonneg _)] using hh

private lemma pair_aestronglyMeasurable
    {V K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace K] [TopologicalSpace.PseudoMetrizableSpace K]
    (B : K → V →L[ℝ] V →L[ℝ] ℝ)
    (hc : Continuous (fun z : K × (V × V) => B z.1 z.2.1 z.2.2))
    (p : ℝ → K) (hp : Continuous p) (μ : Measure ℝ)
    (f h : ℝ → V) (hf : AEStronglyMeasurable f μ) (hh : AEStronglyMeasurable h μ) :
    AEStronglyMeasurable (fun r => B (p r) (f r) (h r)) μ := by
  have hpair : AEStronglyMeasurable (fun r => (p r, (f r, h r))) μ :=
    hp.aestronglyMeasurable.prodMk (hf.prodMk hh)
  exact hc.comp_aestronglyMeasurable hpair

section IntegralPair
variable {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {μ : Measure α}
variable (B : α → V →L[ℝ] V →L[ℝ] ℝ)
  (hm : ∀ f h : α → V, AEStronglyMeasurable f μ → AEStronglyMeasurable h μ →
    AEStronglyMeasurable (fun x => B x (f x) (h x)) μ)
  {C : ℝ} (hb : ∀ x v w, |B x v w| ≤ C * ‖v‖ * ‖w‖)

include hm hb in
private lemma integral_pair_integrable (f h : Lp V 2 μ) :
    Integrable (fun x => B x (f x) (h x)) μ := by
  apply (((Lp.memLp f).norm.integrable_mul (Lp.memLp h).norm).const_mul C).mono'
    (hm f h (Lp.memLp f).aestronglyMeasurable (Lp.memLp h).aestronglyMeasurable)
  exact ae_of_all _ (fun x => by
    simpa only [Real.norm_eq_abs, Pi.mul_apply, mul_assoc] using hb x (f x) (h x))

private def integrated_bilin_test (hC : 0 ≤ C) (h : Lp V 2 μ) : Lp V 2 μ →L[ℝ] ℝ := by
  let ℓ : Lp V 2 μ →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, B x (f x) (h x) ∂μ
      map_add' := by
        intro f k
        rw [← integral_add (integral_pair_integrable B hm hb f h)
          (integral_pair_integrable B hm hb k h)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f k] with x hx
        rw [hx, Pi.add_apply, map_add, add_apply]
      map_smul' := by
        intro r f
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul r f] with x hx
        simp only [hx, Pi.smul_apply, map_smul, smul_apply, smul_eq_mul] }
  apply ℓ.mkContinuous (C * ‖h‖)
  intro f
  change ‖∫ x, B x (f x) (h x) ∂μ‖ ≤ _
  calc
    _ ≤ ∫ x, ‖B x (f x) (h x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, C * (‖f x‖ * ‖h x‖) ∂μ :=
      integral_mono (integral_pair_integrable B hm hb f h).norm
        (((Lp.memLp f).norm.integrable_mul (Lp.memLp h).norm).const_mul C)
        (fun x => by simpa only [Real.norm_eq_abs, Pi.mul_apply, mul_assoc] using hb x (f x) (h x))
    _ = C * (∫ x, ‖f x‖ * ‖h x‖ ∂μ) := integral_const_mul _ _
    _ ≤ C * (‖f‖ * ‖h‖) := mul_le_mul_of_nonneg_left (integral_norm_mul f h) hC
    _ = (C * ‖h‖) * ‖f‖ := by ring

end IntegralPair
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
variable (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
  {K : Set ℝ} {C B KR : ℝ}
  (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
  (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
  (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
    |ricciTensor (g t) x v v| ≤ KR * (g t).inner x v v)

def vectorMetricFamilyRicci (t : K) :
    TensorH1Compl q 1 0 →L[ℝ] TensorH1Compl q 1 0 →L[ℝ] ℝ :=
  let F := (vectorH1MetricEquiv q (g t.val) (hb t.val t.property)
    (hA t.val t.property)).toContinuousLinearMap
  let j := (TensorH1ComplToTensorL2 (g t.val) 1 0).comp F
  (vectorL2RicciForm (g t.val) (hR t.val t.property)).bilinearComp j j

def vectorMetricFamilyFlux (t : K) :
    TensorH1Compl q 1 0 →L[ℝ] TensorH1Compl q 1 0 →L[ℝ] ℝ :=
  vectorMetricFamilyRicci q g hb hA hR t - vectorMetricFamilyEnergy q g hb hA t

private lemma mass_norm_le (m : SmoothRiemannianMetric I M) (a : TensorH1Compl m 1 0) :
    ‖TensorH1ComplToTensorL2 m 1 0 a‖ ≤ ‖a‖ := by
  refine UniformSpace.Completion.induction_on a (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro S
  rw [UniformSpace.Completion.norm_coe]
  change ‖TensorH1ComplToTensorL2 m 1 0 (smoothToTensorH1Compl m 1 0 S)‖ ≤ ‖S‖
  rw [TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe, UniformSpace.Completion.norm_coe]
  exact SmoothCcTensorH1.l2Norm_le_h1Norm S

theorem vectorMetricFamilyFlux_bound (hKR : 0 ≤ KR) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (t : K) (a b : TensorH1Compl q 1 0),
      |vectorMetricFamilyMass q g hb hA t a b| ≤ L * ‖a‖ * ‖b‖ ∧
      |vectorMetricFamilyRicci q g hb hA hR t a b| ≤ L * ‖a‖ * ‖b‖ ∧
      |vectorMetricFamilyFlux q g hb hA hR t a b| ≤ L * ‖a‖ * ‖b‖
 := by
  let Q := Real.sqrt (C ^ Module.finrank ℝ E) *
    (C + 2 * (Module.finrank ℝ E : ℝ) * C ^ 2 * (1 + B ^ 2))
  let P := (Q + 1) ^ 2
  let L := max 1 ((KR + 1) * P)
  refine ⟨L, le_max_left _ _, fun t a b => ?_⟩
  have hC : 0 ≤ C := zero_le_one.trans (hb t.val t.property).1
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  let F := vectorH1MetricEquiv q (g t.val) (hb t.val t.property) (hA t.val t.property)
  have hN (z : TensorH1Compl q 1 0) : ‖F z‖ ≤ (Q + 1) * ‖z‖ := by
    have hz := (vectorH1MetricEquiv_norm_sq_le q (g t.val)
      (hb t.val t.property) (hA t.val t.property)).1 z
    change ‖F z‖ ^ 2 ≤ Q * ‖z‖ ^ 2 at hz
    have hh : Q ≤ (Q + 1) ^ 2 := by nlinarith [sq_nonneg Q]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    exact hz.trans (by simpa only [mul_pow] using
      mul_le_mul_of_nonneg_right hh (sq_nonneg ‖z‖))
  have hp : ‖F a‖ * ‖F b‖ ≤ P * ‖a‖ * ‖b‖ := by
    have hh := mul_le_mul (hN a) (hN b) (norm_nonneg _) (by positivity)
    dsimp only [P]
    nlinarith only [hh]
  have hprod : ‖TensorH1ComplToTensorL2 (g t.val) 1 0 (F a)‖ *
      ‖TensorH1ComplToTensorL2 (g t.val) 1 0 (F b)‖ ≤ P * ‖a‖ * ‖b‖ :=
    (mul_le_mul (mass_norm_le _ _) (mass_norm_le _ _) (norm_nonneg _) (norm_nonneg _)).trans hp
  have hm : |vectorMetricFamilyMass q g hb hA t a b| ≤ P * ‖a‖ * ‖b‖ :=
    (abs_real_inner_le_norm _ _).trans hprod
  have hr : |vectorMetricFamilyRicci q g hb hA hR t a b| ≤ KR * P * ‖a‖ * ‖b‖ := by
    have hh := vectorL2RicciForm_bound (g t.val) (hR t.val t.property)
      (TensorH1ComplToTensorL2 (g t.val) 1 0 (F a))
      (TensorH1ComplToTensorL2 (g t.val) 1 0 (F b))
    exact hh.trans (by simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left hprod hKR)
  have he : |vectorMetricFamilyEnergy q g hb hA t a b| ≤ P * ‖a‖ * ‖b‖ :=
    (vectorH1Energy_bound (g t.val) (F a) (F b)).trans hp
  have hP : 0 ≤ P := sq_nonneg _
  have hPL : P ≤ L := (by nlinarith : P ≤ (KR + 1) * P).trans (le_max_right _ _)
  have hRL : KR * P ≤ L :=
    (by nlinarith : KR * P ≤ (KR + 1) * P).trans (le_max_right _ _)
  have hle {a₁ a₂ : ℝ} (h : a₁ ≤ a₂) :
      a₁ * ‖a‖ * ‖b‖ ≤ a₂ * ‖a‖ * ‖b‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (norm_nonneg _)
  refine ⟨hm.trans (hle hPL), hr.trans (hle hRL), ?_⟩
  change |vectorMetricFamilyRicci q g hb hA hR t a b -
    vectorMetricFamilyEnergy q g hb hA t a b| ≤ _
  calc
    _ ≤ |vectorMetricFamilyRicci q g hb hA hR t a b| +
        |vectorMetricFamilyEnergy q g hb hA t a b| := abs_sub _ _
    _ ≤ KR * P * ‖a‖ * ‖b‖ + P * ‖a‖ * ‖b‖ := add_le_add hr he
    _ = ((KR + 1) * P) * ‖a‖ * ‖b‖ := by ring
    _ ≤ L * ‖a‖ * ‖b‖ := hle (le_max_right _ _)
theorem vectorMetricFamilyRicci_core
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (t : K) (u v : V) :
    Integrable (fun x => ricciTensor (g t.val) x (J u x) (J v x))
      (riemannianVolumeMeasure I M (g t.val)) ∧
    vectorMetricFamilyRicci q g hb hA hR t
      (smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ u))
      (smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ v)) =
      ∫ x, ricciTensor (g t.val) x (J u x) (J v x)
        ∂riemannianVolumeMeasure I M (g t.val)
 := by
  have hr := vectorL2RicciForm_core (g t.val) (hR t.val t.property)
    ⟨J u, hJ u⟩ ⟨J v, hJ v⟩
  refine ⟨hr.1, ?_⟩
  have ht (z : V) :
      vectorH1MetricEquiv q (g t.val) (hb t.val t.property) (hA t.val t.property)
        (smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ z)) =
      smoothToTensorH1Compl (g t.val) 1 0 (vectorCoreToTensorH1 (g t.val) J hJ z) :=
    vectorH1MetricEquiv_core q (g t.val) (hb t.val t.property) (hA t.val t.property) _
  change vectorL2RicciForm (g t.val) (hR t.val t.property)
    (TensorH1ComplToTensorL2 (g t.val) 1 0
      (vectorH1MetricEquiv q (g t.val) (hb t.val t.property) (hA t.val t.property)
        (smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ u))))
    (TensorH1ComplToTensorL2 (g t.val) 1 0
      (vectorH1MetricEquiv q (g t.val) (hb t.val t.property) (hA t.val t.property)
        (smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ v)))) = _
  rw [ht, ht, TensorH1ComplToTensorL2_vectorCoreToTensorH1,
    TensorH1ComplToTensorL2_vectorCoreToTensorH1]
  exact hr.2
theorem vectorMetricFamilyFlux_finite
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (t : K) (u v : V) :
    vectorMetricFamilyFlux q g hb hA hR t
      (smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ u))
      (smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ v)) =
      vectorGalerkinDualDerivative (g t.val) J hJ u v
 := by
  change vectorMetricFamilyRicci q g hb hA hR t _ _ -
    vectorMetricFamilyEnergy q g hb hA t _ _ = _
  rw [(vectorMetricFamilyRicci_core q g hb hA hR J hJ t u v).2]
  rw [vectorGalerkinDualDerivative_apply]
  congr 1
  change vectorH1Energy (g t.val)
    (vectorH1MetricEquiv q (g t.val) (hb t.val t.property) (hA t.val t.property)
      (smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ u)))
    (vectorH1MetricEquiv q (g t.val) (hb t.val t.property) (hA t.val t.property)
      (smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ v))) = _
  rw [vectorH1MetricEquiv_core, vectorH1MetricEquiv_core]
  exact (vectorH1Energy_core (g t.val) J hJ u v).2

theorem vectorMetricFamilyFlux_continuous {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) (hKD : K ⊆ D.regular) (hKR : 0 ≤ KR) :
    Continuous (fun p : K × (TensorH1Compl q 1 0 × TensorH1Compl q 1 0) =>
      vectorMetricFamilyMass q g hb hA p.1 p.2.1 p.2.2) ∧
    Continuous (fun p : K × (TensorH1Compl q 1 0 × TensorH1Compl q 1 0) =>
      vectorMetricFamilyRicci q g hb hA hR p.1 p.2.1 p.2.2) ∧
    Continuous (fun p : K × (TensorH1Compl q 1 0 × TensorH1Compl q 1 0) =>
      vectorMetricFamilyFlux q g hb hA hR p.1 p.2.1 p.2.2)
 := by
  let Cc := compactlySupportedSmoothTangentSections I M
  let core (U : Cc) := smoothToTensorH1Compl q 1 0
    (vectorCoreToTensorH1 q Cc.subtype compactlySupportedSmoothTangentSections_support U)
  have hc (U V : Cc) :
      Continuous (fun t => vectorMetricFamilyMass q g hb hA t (core U) (core V)) ∧
      Continuous (fun t => vectorMetricFamilyRicci q g hb hA hR t (core U) (core V)) ∧
      Continuous (fun t => vectorMetricFamilyFlux q g hb hA hR t (core U) (core V)) := by
    let A : ℝ × ℝ →ₗ[ℝ] Cc :=
      (LinearMap.fst ℝ ℝ ℝ).smulRight U + (LinearMap.snd ℝ ℝ ℝ).smulRight V
    let J := Cc.subtype.comp A
    have hJ (p : ℝ × ℝ) : HasCompactSupport (J p : ∀ x, TangentSpace I x) :=
      (A p).property
    have hcoreU : smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ (1, 0)) =
        core U := by
          congr 1
          apply SmoothCcTensorH1.ext
          apply SmoothCcTensor.ext
          change covectorEvaluationField (J _) = covectorEvaluationField _
          congr 1
          simp [J, A]
    have hcoreV : smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ (0, 1)) =
        core V := by
          congr 1
          apply SmoothCcTensorH1.ext
          apply SmoothCcTensor.ext
          change covectorEvaluationField (J _) = covectorEvaluationField _
          congr 1
          simp [J, A]
    have htransport (t : K) (z : ℝ × ℝ) :
        vectorH1MetricEquiv q (g t.val) (hb t.val t.property) (hA t.val t.property)
          (smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ z)) =
        smoothToTensorH1Compl (g t.val) 1 0 (vectorCoreToTensorH1 (g t.val) J hJ z) :=
      vectorH1MetricEquiv_core q (g t.val) (hb t.val t.property) (hA t.val t.property) _
    have hmcore (t : K) : vectorMetricFamilyMass q g hb hA t (core U) (core V) =
        vectorGalerkinMass (g t.val) J hJ (1, 0) (0, 1) := by
      rw [← hcoreU, ← hcoreV]
      change ⟪TensorH1ComplToTensorL2 (g t.val) 1 0
          (vectorH1MetricEquiv q (g t.val) (hb t.val t.property) (hA t.val t.property)
            (smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ (1, 0)))),
        TensorH1ComplToTensorL2 (g t.val) 1 0
          (vectorH1MetricEquiv q (g t.val) (hb t.val t.property) (hA t.val t.property)
            (smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ (0, 1))))⟫_ℝ = _
      rw [htransport, htransport, TensorH1ComplToTensorL2_vectorCoreToTensorH1,
        TensorH1ComplToTensorL2_vectorCoreToTensorH1, inner_vectorCoreToTensor]
      rfl
    have hecore (t : K) : vectorMetricFamilyEnergy q g hb hA t (core U) (core V) =
        vectorDirichletForm (g t.val) J hJ (1, 0) (0, 1) := by
      rw [← hcoreU, ← hcoreV]
      change vectorH1Energy (g t.val)
        (vectorH1MetricEquiv q (g t.val) (hb t.val t.property) (hA t.val t.property)
          (smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ (1, 0))))
        (vectorH1MetricEquiv q (g t.val) (hb t.val t.property) (hA t.val t.property)
          (smoothToTensorH1Compl q 1 0 (vectorCoreToTensorH1 q J hJ (0, 1)))) = _
      rw [htransport, htransport]
      exact (vectorH1Energy_core (g t.val) J hJ (1, 0) (0, 1)).2
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    let G : MetricConnectionFamilyOn (I := I) (M := M) D := {
      metric := g
      connection := fun t =>
        DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (g t)
      metricCompatible := fun t =>
        DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_isMetricCompatible
          (g t) }
    have hm := vectorGalerkinMass_continuousOn (G := G) hg hKD J hJ
    have hd := vectorDirichletForm_continuousOn hg hKD J hJ
    have hmc : Continuous (fun t => vectorMetricFamilyMass q g hb hA t (core U) (core V)) := by
      have hh := ((hm.clm_apply (continuousOn_const (c := (1, 0)))).clm_apply
        (continuousOn_const (c := (0, 1)))).comp_continuous
        continuous_subtype_val (fun t : K => t.property)
      exact hh.congr (fun t => (hmcore t).symm)
    have hec : Continuous (fun t => vectorMetricFamilyEnergy q g hb hA t (core U) (core V)) := by
      have hh := ((hd.clm_apply (continuousOn_const (c := (1, 0)))).clm_apply
        (continuousOn_const (c := (0, 1)))).comp_continuous
        continuous_subtype_val (fun t : K => t.property)
      exact hh.congr (fun t => (hecore t).symm)
    have hrc : Continuous (fun t => vectorMetricFamilyRicci q g hb hA hR t (core U) (core V)) := by
      have hi : ContinuousOn (fun t => ∫ x, ricciTensor (g t) x (U.val x) (V.val x)
          ∂riemannianVolumeMeasure I M (g t)) K := by
        refine continuousOn_integral_riemannianVolumeMeasure_of_compact_support g
          (hg.chartGramMatrix_continuousOn (G := G) hKD)
          (fun t x => ricciTensor (g t) x (U.val x) (V.val x)) ?_ U.property ?_
        · exact (hg.ricciPair_continuousOn U.val V.val).mono (Set.prod_mono hKD subset_rfl)
        · intro t _ x hx
          have hz : U.val x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
          rw [hz, (ricciTensor _ x).map_zero₂]
      have hh := hi.comp_continuous continuous_subtype_val (fun t : K => t.property)
      exact hh.congr (fun t => (vectorMetricFamilyRicci_core q g hb hA hR Cc.subtype
        compactlySupportedSmoothTangentSections_support t U V).2.symm)
    exact ⟨hmc, hrc, hrc.sub hec⟩
  obtain ⟨L, _, hL⟩ := vectorMetricFamilyFlux_bound q g hb hA hR hKR
  have hd : Dense (Set.range core) := denseRange_compactTangentTensorH1 q
  refine ⟨?_, ?_, ?_⟩
  · apply continuous_bilin_of_dense _ (fun t a b => (hL t a b).1) hd
    rintro a ⟨U, rfl⟩ b ⟨V, rfl⟩
    exact (hc U V).1
  · apply continuous_bilin_of_dense _ (fun t a b => (hL t a b).2.1) hd
    rintro a ⟨U, rfl⟩ b ⟨V, rfl⟩
    exact (hc U V).2.1
  · apply continuous_bilin_of_dense _ (fun t a b => (hL t a b).2.2) hd
    rintro a ⟨U, rfl⟩ b ⟨V, rfl⟩
    exact (hc U V).2.2

theorem vectorMetricFamilyFlux_weak_tests {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) (hKD : K ⊆ D.regular) (hKR : 0 ≤ KR)
    (p : ℝ → K) (hp : Continuous p) (ν : Measure ℝ)
    (X : ℕ → Lp (TensorH1Compl q 1 0) 2 ν) (W : Lp (TensorH1Compl q 1 0) 2 ν)
    (hweak : ∀ ℓ : Lp (TensorH1Compl q 1 0) 2 ν →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (X n)) atTop (𝓝 (ℓ W))) :
    let passes := fun F : K →
        TensorH1Compl q 1 0 →L[ℝ] TensorH1Compl q 1 0 →L[ℝ] ℝ =>
      ∀ Z : Lp (TensorH1Compl q 1 0) 2 ν,
        Integrable (fun r => F (p r) (W r) (Z r)) ν ∧
        (∀ n, Integrable (fun r => F (p r) (X n r) (Z r)) ν) ∧
        Tendsto (fun n => ∫ r, F (p r) (X n r) (Z r) ∂ν) atTop
          (𝓝 (∫ r, F (p r) (W r) (Z r) ∂ν))
    passes (vectorMetricFamilyMass q g hb hA) ∧
    passes (vectorMetricFamilyRicci q g hb hA hR) ∧
    passes (vectorMetricFamilyFlux q g hb hA hR)
 := by
  intro passes
  have hc := vectorMetricFamilyFlux_continuous q g hb hA hR hg hKD hKR
  obtain ⟨L, hL, hLb⟩ := vectorMetricFamilyFlux_bound q g hb hA hR hKR
  have hall (F : K → TensorH1Compl q 1 0 →L[ℝ] TensorH1Compl q 1 0 →L[ℝ] ℝ)
      (hcF : Continuous (fun z : K ×
        (TensorH1Compl q 1 0 × TensorH1Compl q 1 0) => F z.1 z.2.1 z.2.2))
      (hF : ∀ t a b, |F t a b| ≤ L * ‖a‖ * ‖b‖) : passes F := by
    intro Z
    have hm := pair_aestronglyMeasurable F hcF p hp ν
    have hbF := fun r a b => hF (p r) a b
    exact ⟨integral_pair_integrable _ hm hbF W Z,
      fun n => integral_pair_integrable _ hm hbF (X n) Z,
      hweak (integrated_bilin_test _ hm hbF (zero_le_one.trans hL) Z)⟩
  exact ⟨hall _ hc.1 (fun t a b => (hLb t a b).1),
    hall _ hc.2.1 (fun t a b => (hLb t a b).2.1),
    hall _ hc.2.2 (fun t a b => (hLb t a b).2.2)⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
