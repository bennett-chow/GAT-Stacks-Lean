/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarGalerkinTrials
import RicciFlow.Analysis.Sobolev.ScalarGalerkinCompactWeakLimit
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Sequences
import Mathlib.Data.Nat.Pairing

/-!
# Support-controlled compact scalar tests

A countable native scalar core is refined by compact support before assembling
its genuine finite Galerkin trial tuples and physical test limits.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- Native scalar integration uses the Borel measurable structure. -/
private local instance : MeasurableSpace M := borel M
/-- Compatibility of the native Borel measurable structure. -/
private local instance : BorelSpace M := ⟨rfl⟩


private def compactLift (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    TensorH1Compl g 0 0 :=
  smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g f hf hfc⟩

private lemma exists_supported_dense_core (g : SmoothRiemannianMetric I M) :
    ∃ (v : ℕ → M → ℝ) (hv : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (v i))
      (hc : ∀ i, HasCompactSupport (v i)),
      DenseRange (fun i => compactLift g (v i) (hv i) (hc i)) ∧
      ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
        ∃ L : Set M, IsCompact L ∧ tsupport ψ ⊆ L ∧
          ∃ τ : ℕ → ℕ, (∀ k, tsupport (v (τ k)) ⊆ L) ∧
            Tendsto (fun k => compactLift g (v (τ k)) (hv (τ k)) (hc (τ k)))
              atTop (𝓝 (compactLift g ψ hψ hψc)) := by
  classical
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let K := CompactExhaustion.choice M
  let S (k : ℕ) : Set (TensorH1Compl g 0 0) :=
    {a | ∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f),
      tsupport f ⊆ K k ∧ a = compactLift g f hf hfc}
  have hne (k : ℕ) : Nonempty (S k) := by
    refine ⟨⟨compactLift g (fun _ => 0) contMDiff_const HasCompactSupport.zero, ?_⟩⟩
    exact ⟨fun _ => 0, contMDiff_const, HasCompactSupport.zero, by simp, rfl⟩
  let s (k : ℕ) : ℕ → S k := @TopologicalSpace.denseSeq (S k) _ _ (hne k)
  have hs (k) : DenseRange (s k) := @TopologicalSpace.denseRange_denseSeq (S k) _ _ (hne k)
  choose f hf hfc hsup he using fun k j => (s k j).property
  let v (i : ℕ) : M → ℝ := f (Nat.unpair i).1 (Nat.unpair i).2
  have hv (i) : ContMDiff I 𝓘(ℝ) ∞ (v i) := hf _ _
  have hc (i) : HasCompactSupport (v i) := hfc _ _
  have happ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ) :
      ∃ L : Set M, IsCompact L ∧ tsupport ψ ⊆ L ∧
        ∃ τ : ℕ → ℕ, (∀ k, tsupport (v (τ k)) ⊆ L) ∧
          Tendsto (fun k => compactLift g (v (τ k)) (hv (τ k)) (hc (τ k)))
            atTop (𝓝 (compactLift g ψ hψ hψc)) := by
    obtain ⟨k, hk⟩ := K.exists_superset_of_isCompact hψc
    let b : S k := ⟨compactLift g ψ hψ hψc, ψ, hψ, hψc, hk, rfl⟩
    obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.mp (hs k b)
    choose j hj using hz
    refine ⟨K k, K.isCompact k, hk, fun n => Nat.pair k (j n), ?_, ?_⟩
    · intro n
      simpa only [v, Nat.unpair_pair] using hsup k (j n)
    · have ht := continuous_subtype_val.continuousAt.tendsto.comp hlim
      have heq (n) : compactLift g (v (Nat.pair k (j n)))
          (hv (Nat.pair k (j n))) (hc (Nat.pair k (j n))) = (z n).val := by
        simpa only [v, Nat.unpair_pair] using
          (he k (j n)).symm.trans (congrArg Subtype.val (hj n))
      simpa only [heq, Function.comp_def, b] using ht
  refine ⟨v, hv, hc, ?_, happ⟩
  apply Dense.of_closure
  apply (dense_scalar_lifts_tensorH1Compl g).mono
  rintro b ⟨ψ, hψ, hψc, rfl⟩
  obtain ⟨L, hL, hψL, τ, hτ, ht⟩ := happ ψ hψ hψc
  exact isClosed_closure.mem_of_tendsto ht
    (Eventually.of_forall fun k => subset_closure ⟨τ k, rfl⟩)


/-- A countable compact smooth native core with support-controlled approximation
of every compact test and literal finite Galerkin trial maps. -/
theorem exists_supported_scalarGalerkinTests (g : SmoothRiemannianMetric I M) :
  ∃ (v : ℕ → M → ℝ) (hv : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (v i))
    (hc : ∀ i, HasCompactSupport (v i)),
    let a := fun i => smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (v i) (hv i) (hc i)⟩ : SmoothCcTensorH1 g 0 0)
    let W := fun n => scalarH1CountableSpan g v hv hc n
    DenseRange a ∧ DenseRange (fun i => scalarH1ToL2 g (a i)) ∧
    (∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
      let b := smoothToTensorH1Compl g 0 0
        (⟨SmoothCcTensor.ofScalar g ψ hψ hψc⟩ : SmoothCcTensorH1 g 0 0)
      ∃ (L : Set M), IsCompact L ∧ tsupport ψ ⊆ L ∧
        ∃ τ : ℕ → ℕ, (∀ k, tsupport (v (τ k)) ⊆ L) ∧
          Tendsto (fun k => a (τ k)) atTop (𝓝 b)) ∧
    ∃ (φ : ∀ n, Fin (Module.finrank ℝ (W n)) → M → ℝ)
      (hφ : ∀ n i, ContMDiff I 𝓘(ℝ) ∞ (φ n i))
      (hφc : ∀ n i, HasCompactSupport (φ n i)),
      let J := fun n => scalarCompactTrialMap g (φ n) (hφ n) (hφc n)
      (∀ n, J n = (W n).subtypeL) ∧ (∀ n, Injective (J n)) ∧
      (∀ n, LinearMap.range (J n).toLinearMap = W n) ∧
      (∀ n i, tsupport (φ n i) ⊆ ⋃ j : Fin n, tsupport (v j)) ∧
      (∀ n (w : W n), tsupport (scalarCompactTrialFunction (φ n) w) ⊆
        ⋃ j : Fin n, tsupport (v j)) ∧
      (∀ i, ∀ᶠ n in atTop, ∃ w : W n, J n w = a i) ∧
      (∀ m n (hmn : m ≤ n) (w : W m),
        scalarCompactTrialFunction (φ n)
          (Submodule.inclusion (scalarH1CountableSpan_mono g v hv hc hmn) w) =
        scalarCompactTrialFunction (φ m) w) := by
  classical
  obtain ⟨v, hv, hc, hd, happ⟩ := exists_supported_dense_core g
  refine ⟨v, hv, hc, ?_⟩
  intro a W
  have hdL : DenseRange (fun i => scalarH1ToL2 g (a i)) :=
    (scalarH1ToL2_denseRange g).comp hd (scalarH1ToL2 g).continuous
  choose φ hφ hφc hprop using fun n => exists_scalarCompactPrefixTrials g v hv hc n
  refine ⟨hd, hdL, happ, φ, hφ, hφc, ?_⟩
  intro J
  have hJ (n) : J n = (W n).subtypeL := (hprop n).1
  refine ⟨hJ, fun n => (hprop n).2.1, fun n => (hprop n).2.2.1,
    fun n => (hprop n).2.2.2.1, fun n => (hprop n).2.2.2.2.1, ?_, ?_⟩
  · intro i
    filter_upwards [eventually_ge_atTop (i+1)] with n hn
    have ha : a i ∈ W n :=
      Submodule.subset_span ⟨⟨i, Nat.lt_of_succ_le hn⟩, rfl⟩
    refine ⟨⟨a i, ha⟩, ?_⟩
    rw [hJ]
    rfl
  · intro m n hmn w
    let z := Submodule.inclusion (scalarH1CountableSpan_mono g v hv hc hmn) w
    have heJ : J n z = J m w := by rw [hJ, hJ]; rfl
    let := riemannianVolumeMeasure_isOpenPosMeasure g
    have hn := scalarCompactTrialMap_scalar g (φ n) (hφ n) (hφc n) z
    have hm := scalarCompactTrialMap_scalar g (φ m) (hφ m) (hφc m) w
    change (fun x => scalarH1ToL2 g (J n z) x) =ᵐ[_] _ at hn
    rw [heJ] at hn
    apply Measure.eq_of_ae_eq (hn.symm.trans hm)
    · exact (ContMDiff.sum fun i _ => contMDiff_const.mul (hφ n i)).continuous
    · exact (ContMDiff.sum fun i _ => contMDiff_const.mul (hφ m i)).continuous


private lemma compactLift_ae (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    (fun x => scalarH1ToL2 g (compactLift g f hf hfc) x) =ᵐ[
      riemannianVolumeMeasure I M g] f := by
  rw [compactLift, scalarH1ToL2_smoothToTensorH1Compl]
  simpa only [SmoothCcTensor.scalar0_ofScalar] using
    (SmoothCcTensor.memLp_scalar0 g (SmoothCcTensor.ofScalar g f hf hfc) 2).coeFn_toLp

private lemma compactLift_sub (g : SmoothRiemannianMetric I M)
    (f h : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hfc : HasCompactSupport f) (hhc : HasCompactSupport h) :
    compactLift g (fun x => f x - h x) (hf.sub hh) (hfc.sub hhc) =
      compactLift g f hf hfc - compactLift g h hh hhc := by
  apply scalarH1ToL2_injective g
  rw [map_sub]
  apply Lp.ext
  filter_upwards [compactLift_ae g f hf hfc, compactLift_ae g h hh hhc,
    compactLift_ae g (fun x => f x - h x) (hf.sub hh) (hfc.sub hhc),
    Lp.coeFn_sub (scalarH1ToL2 g (compactLift g f hf hfc))
      (scalarH1ToL2 g (compactLift g h hh hhc))] with x h1 h2 h3 h4
  exact h3.trans (by rw [h4, Pi.sub_apply, h1, h2])

omit [I.Boundaryless] in
private lemma volume_bound (g₀ q : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g₀ q C) :
    riemannianVolumeMeasure I M q ≤
      ENNReal.ofReal (Real.sqrt (C ^ Module.finrank ℝ E)) • riemannianVolumeMeasure I M g₀ :=
  volumeMeasure_le g₀ q (lt_of_lt_of_le zero_lt_one hb.1)
    (fun x v => (hb.2 x (mem_univ x) v).2)

private def volumeChange (g₀ q : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g₀ q C) :
    Lp ℝ 2 (riemannianVolumeMeasure I M g₀) →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M q) :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (volume_bound g₀ q hb)

omit [I.Boundaryless] in
private lemma volumeChange_ae (g₀ q : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g₀ q C)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) :
    (volumeChange g₀ q hb f : M → ℝ) =ᵐ[riemannianVolumeMeasure I M q] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (volume_bound g₀ q hb) f

omit [I.Boundaryless] in
private lemma volumeChange_bound (g₀ q : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g₀ q C)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) :
    ‖volumeChange g₀ q hb f‖ ≤
      (Real.sqrt (C ^ Module.finrank ℝ E)) ^ (1 / 2 : ℝ) * ‖f‖ := by
  apply (volumeChange g₀ q hb).le_opNorm f |>.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg f)
  simpa [volumeChange] using Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2)
    ENNReal.ofReal_ne_top (volume_bound g₀ q hb)

private lemma lp_square {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {μ : Measure α} (f : Lp V 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private lemma holder_pair {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f h : Lp ℝ 2 μ) :
    (∫ x, |f x| * |h x| ∂μ) ≤ ‖f‖ * ‖h‖ := by
  change (∫ x, ‖f x‖ * ‖h x‖ ∂μ) ≤ ‖f‖ * ‖h‖
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp (fun x => ‖f x‖) (ENNReal.ofReal 2) μ by simpa using (Lp.memLp f).norm)
    (show MemLp (fun x => ‖h x‖) (ENNReal.ofReal 2) μ by simpa using (Lp.memLp h).norm)
  have hroot (r : ℝ) (hr : 0 ≤ r) : (r ^ 2) ^ ((2 : ℝ)⁻¹) = r := by
    rw [show (2 : ℝ)⁻¹ = (1/2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq hr]
  simpa only [norm_norm, Real.rpow_two, one_div, lp_square,
    hroot _ (norm_nonneg _)] using hh

private lemma weighted_pair_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f h : Lp ℝ 2 μ) {p : α → ℝ} (hi : Integrable p μ) {S : ℝ} (hS : 0 ≤ S)
    (hp : ∀ᵐ x ∂μ, |p x| ≤ S * (|f x| * |h x|)) :
    |∫ x, p x ∂μ| ≤ S * ‖f‖ * ‖h‖ := by
  have hh : Integrable (fun x => |f x| * |h x|) μ :=
    (Lp.memLp f).norm.integrable_mul (Lp.memLp h).norm
  calc
    _ ≤ ∫ x, |p x| ∂μ := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm p
    _ ≤ ∫ x, S * (|f x| * |h x|) ∂μ := integral_mono_ae hi.norm (hh.const_mul S) hp
    _ = S * (∫ x, |f x| * |h x| ∂μ) := integral_const_mul _ _
    _ ≤ S * (‖f‖ * ‖h‖) := mul_le_mul_of_nonneg_left (holder_pair f h) hS
    _ = _ := by ring

omit [SigmaCompactSpace M] in
private lemma scalar_compact_bound {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {lo hi : ℝ} (hKD : Icc lo hi ⊆ D.regular)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    {L : Set M} (hL : IsCompact L) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ t ∈ Icc lo hi, ∀ x ∈ L, |metricScalarAt (g t) x| ≤ S := by
  have hgram (α : M) (i j : Fin (Module.finrank ℝ E)) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) α p.2 i j)
        (D.regular ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
    apply chartGramMatrix_joint_contMDiffOn g D.regular
    intro p hp
    exact (hg.metricCLMSmoothAt (t := p.1) (x := p.2)
      (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt
  have hc := continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn
    (I := I) (g := g) D.regular_isOpen hgram
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hL).exists_bound_of_continuousOn
    (hc.mono (prod_mono hKD (subset_univ _)))
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro t ht x hx
  have hh := hB (t, x) ⟨ht, hx⟩
  rw [PDE.RicciFlow.traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g (hpde t ht)] at hh
  have hn := abs_nonneg (metricScalarAt (g t) x)
  norm_num only [Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hh
  exact le_trans (by linarith) (le_max_right _ _)

private lemma energy_physical (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hψc : HasCompactSupport ψ)
    (t : K) (a : TensorH1Compl g₀ 0 0) :
    let T := scalarH1MetricEquiv g₀ (g t) (hb t t.property)
    let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
    Integrable (fun x => (g t).inner x (scalarGlobalGradient (g t) (T a) x)
      (gradFun (g t) ψ x)) (riemannianVolumeMeasure I M (g t)) ∧
    scalarMetricFamilyEnergy g₀ g hb t a b =
      ∫ x, (g t).inner x (scalarGlobalGradient (g t) (T a) x)
        (gradFun (g t) ψ x) ∂riemannianVolumeMeasure I M (g t) := by
  intro T b
  let bq := smoothToTensorH1Compl (g t) 0 0 ⟨SmoothCcTensor.ofScalar (g t) ψ hψ hψc⟩
  have hp := scalarGlobalGradient_pairing (g t) (T a) bq
  have hc := scalarGlobalGradient_apply_core (g t) ⟨SmoothCcTensor.ofScalar (g t) ψ hψ hψc⟩
  have he : (fun x => (g t).inner x (scalarGlobalGradient (g t) (T a) x)
      (scalarGlobalGradient (g t) bq x)) =ᵐ[riemannianVolumeMeasure I M (g t)]
        (fun x => (g t).inner x (scalarGlobalGradient (g t) (T a) x) (gradFun (g t) ψ x)) := by
    filter_upwards [hc] with x hx
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      congrArg (fun v : E => (g t).inner x (scalarGlobalGradient (g t) (T a) x) v) hx
  refine ⟨hp.1.congr he, ?_⟩
  change scalarMinimalEnergy (g t) (T a) (T b) = _
  rw [show T b = bq from scalarH1MetricEquiv_ofScalar g₀ (g t) (hb t t.property) ψ hψ hψc]
  change ⟪T a, bq⟫_ℝ - ⟪scalarH1ToL2 (g t) (T a), scalarH1ToL2 (g t) bq⟫_ℝ = _
  rw [hp.2, add_sub_cancel_left]
  exact integral_congr_ae he


private lemma weighted_raw_compact_bound (g₀ q : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g₀ q C)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g₀))
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ)
    (w : M → ℝ) (hi : Integrable (fun x => w x * f x * ψ x)
      (riemannianVolumeMeasure I M q)) {S : ℝ} (hS : 0 ≤ S)
    (hbound : ∀ x, |w x * ψ x| ≤ S * |ψ x|) :
    |∫ x, w x * f x * ψ x ∂riemannianVolumeMeasure I M q| ≤
      S * ((Real.sqrt (C ^ Module.finrank ℝ E)) ^ (1 / 2 : ℝ))^2 *
        ‖f‖ * ‖compactLift g₀ ψ hψ hψc‖ := by
  let A := (Real.sqrt (C ^ Module.finrank ℝ E)) ^ (1 / 2 : ℝ)
  have hA : 0 ≤ A := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  let b := compactLift g₀ ψ hψ hψc
  let f' := volumeChange g₀ q hb f
  let b' := volumeChange g₀ q hb (scalarH1ToL2 g₀ b)
  have hbraw : (b' : M → ℝ) =ᵐ[riemannianVolumeMeasure I M q] ψ :=
    (volumeChange_ae g₀ q hb _).trans
      ((Measure.absolutelyContinuous_of_le_smul (volume_bound g₀ q hb)).ae_eq
        (compactLift_ae g₀ ψ hψ hψc))
  have hfb := volumeChange_bound g₀ q hb f
  have hbb : ‖b'‖ ≤ A * ‖b‖ :=
    (volumeChange_bound g₀ q hb _).trans
      (mul_le_mul_of_nonneg_left (norm_scalarH1ToL2_apply_le g₀ b) hA)
  have hh : |∫ x, w x * f x * ψ x ∂riemannianVolumeMeasure I M q| ≤
      S * ‖f'‖ * ‖b'‖ := by
    apply weighted_pair_bound f' b' hi hS
    filter_upwards [volumeChange_ae g₀ q hb f, hbraw] with x hx hy
    rw [hx, hy]
    calc
      |w x * f x * ψ x| = |f x| * |w x * ψ x| := by rw [← abs_mul]; congr 1; ring
      _ ≤ |f x| * (S * |ψ x|) := mul_le_mul_of_nonneg_left (hbound x) (abs_nonneg _)
      _ = S * (|f x| * |ψ x|) := by ring
  calc
    _ ≤ S * ‖f'‖ * ‖b'‖ := hh
    _ ≤ S * (A * ‖f‖) * (A * ‖b‖) := by gcongr
    _ = S * A^2 * ‖f‖ * ‖b‖ := by ring

private lemma load_physical (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ)
    (t : K) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) :
    let b := compactLift g₀ ψ hψ hψc
    Integrable (fun x => f x * ψ x) (riemannianVolumeMeasure I M (g t)) ∧
    scalarL2MetricFamilyMass g₀ g hb t f (scalarH1ToL2 g₀ b) =
      ∫ x, f x * ψ x ∂riemannianVolumeMeasure I M (g t) ∧
    |∫ x, f x * ψ x ∂riemannianVolumeMeasure I M (g t)| ≤
      ((Real.sqrt (C ^ Module.finrank ℝ E)) ^ (1 / 2 : ℝ))^2 * ‖f‖ * ‖b‖ := by
  intro b
  have hp := scalarL2MetricFamilyMass_pair g₀ g hb t f (scalarH1ToL2 g₀ b)
  have he : (fun x => f x * scalarH1ToL2 g₀ b x) =ᵐ[riemannianVolumeMeasure I M (g t)]
      (fun x => f x * ψ x) := by
    filter_upwards [(Measure.absolutelyContinuous_of_le_smul
      (volume_bound g₀ (g t) (hb t t.property))).ae_eq (compactLift_ae g₀ ψ hψ hψc)] with x hx
    rw [hx]
  have hi := hp.1.congr he
  refine ⟨hi, hp.2.trans (integral_congr_ae he), ?_⟩
  simpa only [one_mul] using weighted_raw_compact_bound g₀ (g t) (hb t t.property)
    f ψ hψ hψc (fun _ => 1) (by simpa only [one_mul] using hi)
    (S := 1) zero_le_one (fun x => by simp)

private lemma l1_error_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) (Q : ℝ) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (z : ℕ → α → ℝ)
    (hm : ∀ k, AEStronglyMeasurable (z k) μ)
    (hb : ∀ k x, |z k x| ≤ Q * f x * δ k) :
    (∀ k, Integrable (z k) μ) ∧
      Tendsto (fun k => ∫ x, |z k x| ∂μ) atTop (𝓝 0) := by
  have hi (k) : Integrable (z k) μ :=
    ((hf.const_mul Q).mul_const (δ k)).mono' (hm k) (ae_of_all _ (hb k))
  refine ⟨hi, ?_⟩
  have hlim : Tendsto (fun k => (Q * ∫ x, f x ∂μ) * δ k) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hδ
  apply squeeze_zero (fun k => integral_nonneg fun _ => abs_nonneg _) _ hlim
  intro k
  calc
    _ ≤ ∫ x, Q * f x * δ k ∂μ := integral_mono (hi k).norm
      ((hf.const_mul Q).mul_const (δ k)) (hb k)
    _ = (Q * ∫ x, f x ∂μ) * δ k := by rw [integral_mul_const, integral_const_mul]

private lemma weighted_l1_error {lo hi : ℝ} (z : ℕ → ℝ → ℝ)
    (hz : ∀ k, Integrable (z k) (volume.restrict (Icc lo hi)))
    (hlim : Tendsto (fun k => ∫ r, |z k r| ∂volume.restrict (Icc lo hi)) atTop (𝓝 0))
    (w : ℝ → ℝ) (hw : ContinuousOn w (Icc lo hi)) :
    (∀ k, Integrable (fun r => w r * z k r) (volume.restrict (Icc lo hi))) ∧
      Tendsto (fun k => ∫ r, w r * z k r ∂volume.restrict (Icc lo hi)) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  have hb : ∀ᵐ r ∂volume.restrict (Icc lo hi), ‖w r‖ ≤ max 0 B := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact (hB r hr).trans (le_max_right _ _)
  have hI (k) := (hz k).bdd_mul (hw.aestronglyMeasurable measurableSet_Icc) hb
  refine ⟨hI, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  have ht : Tendsto (fun k => max 0 B * ∫ r, |z k r| ∂volume.restrict (Icc lo hi))
      atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hlim
  apply squeeze_zero (fun k => norm_nonneg _) _ ht
  intro k
  calc
    _ ≤ ∫ r, ‖w r * z k r‖ ∂volume.restrict (Icc lo hi) := norm_integral_le_integral_norm _
    _ ≤ ∫ r, max 0 B * |z k r| ∂volume.restrict (Icc lo hi) := by
      apply integral_mono_ae (hI k).norm ((hz k).norm.const_mul _)
      filter_upwards [hb] with r hr
      simpa only [norm_mul, Real.norm_eq_abs] using
        mul_le_mul_of_nonneg_right hr (norm_nonneg (z k r))
    _ = max 0 B * ∫ r, |z k r| ∂volume.restrict (Icc lo hi) := integral_const_mul _ _


/-- Geometry-first bounds on a common compact support send native H¹ test convergence
to all four physical spatial and time-integrated error limits. -/
theorem physical_compactTest_passage
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (L : Set M) (hL : IsCompact L) :
  let μ₀ := riemannianVolumeMeasure I M g₀
  let ν := volume.restrict (Icc lo hi)
  let pTime := projIcc lo hi hlt.le
  let μ := fun r : ℝ => riemannianVolumeMeasure I M (g (pTime r))
  let T := fun t : Icc lo hi => scalarH1MetricEquiv g₀ (g t) (hb t t.property)
  ∃ Q : ℝ, 1 ≤ Q ∧
    (∀ t ∈ Icc lo hi, ∀ x ∈ L, |metricScalarAt (g t) x| ≤ Q) ∧
    ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ)
      (χ : ℕ → M → ℝ) (hχ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (χ k))
      (hχc : ∀ k, HasCompactSupport (χ k)),
      tsupport ψ ⊆ L → (∀ k, tsupport (χ k) ⊆ L) →
      let b := smoothToTensorH1Compl g₀ 0 0
        (⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩ : SmoothCcTensorH1 g₀ 0 0)
      let a := fun k => smoothToTensorH1Compl g₀ 0 0
        (⟨SmoothCcTensor.ofScalar g₀ (χ k) (hχ k) (hχc k)⟩ : SmoothCcTensorH1 g₀ 0 0)
      Tendsto a atTop (𝓝 b) →
      ∀ (V : Lp (TensorH1Compl g₀ 0 0) 2 ν) (F : Lp (Lp ℝ 2 μ₀) 2 ν),
      let d := fun k x => χ k x - ψ x
      let m := fun k r => ∫ x, scalarH1ToL2 g₀ (V r) x * d k x ∂μ r
      let e := fun k r => ∫ x, (g (pTime r)).inner x
        (scalarGlobalGradient (g (pTime r)) (T (pTime r) (V r)) x)
        (gradFun (g (pTime r)) (d k) x) ∂μ r
      let c := fun k r => ∫ x, metricScalarAt (g (pTime r)) x *
        scalarH1ToL2 g₀ (V r) x * d k x ∂μ r
      let l := fun k r => ∫ x, F r x * d k x ∂μ r
      (∀ k r,
        Integrable (fun x => scalarH1ToL2 g₀ (V r) x * d k x) (μ r) ∧
        Integrable (fun x => (g (pTime r)).inner x
          (scalarGlobalGradient (g (pTime r)) (T (pTime r) (V r)) x)
          (gradFun (g (pTime r)) (d k) x)) (μ r) ∧
        Integrable (fun x => metricScalarAt (g (pTime r)) x *
          scalarH1ToL2 g₀ (V r) x * d k x) (μ r) ∧
        Integrable (fun x => F r x * d k x) (μ r) ∧
        |m k r| ≤ Q * ‖V r‖ * ‖a k - b‖ ∧
        |e k r| ≤ Q * ‖V r‖ * ‖a k - b‖ ∧
        |c k r| ≤ Q * ‖V r‖ * ‖a k - b‖ ∧
        |l k r| ≤ Q * ‖F r‖ * ‖a k - b‖) ∧
      (∀ k, Integrable (m k) ν ∧ Integrable (e k) ν ∧
        Integrable (c k) ν ∧ Integrable (l k) ν) ∧
      Tendsto (fun k => ∫ r, |m k r| ∂ν) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ r, |e k r| ∂ν) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ r, |c k r| ∂ν) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ r, |l k r| ∂ν) atTop (𝓝 0) ∧
      (∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
        (∀ k, Integrable (fun r => deriv η r * m k r +
          η r * (l k r - e k r - c k r)) ν) ∧
        Tendsto (fun k => ∫ r, deriv η r * m k r +
          η r * (l k r - e k r - c k r) ∂ν) atTop (𝓝 0)) := by
  classical
  intro μ₀ ν pTime μ T
  obtain ⟨S, hS, hs⟩ := scalar_compact_bound hg hKD hpde hL
  let A := (Real.sqrt (C ^ Module.finrank ℝ E)) ^ (1 / 2 : ℝ)
  let B := Real.sqrt (C ^ Module.finrank ℝ E) * C
  have hA : 0 ≤ A := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hC : 0 ≤ C := zero_le_one.trans (hb lo (left_mem_Icc.mpr hlt.le)).1
  have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) hC
  let Q := 1 + S + B + A^2 + S * A^2
  have hQ : 1 ≤ Q := by dsimp only [Q]; nlinarith [sq_nonneg A]
  have hSQ : S ≤ Q := by dsimp only [Q]; nlinarith [sq_nonneg A]
  have hBQ : B ≤ Q := by dsimp only [Q]; nlinarith [sq_nonneg A]
  have hAQ : A^2 ≤ Q := by dsimp only [Q]; nlinarith [sq_nonneg A]
  have hSAQ : S * A^2 ≤ Q := by dsimp only [Q]; nlinarith [sq_nonneg A]
  refine ⟨Q, hQ, fun t ht x hx => (hs t ht x hx).trans hSQ, ?_⟩
  intro ψ hψ hψc χ hχ hχc hψL hχL b a ha V F d m e c l
  have hd (k) : ContMDiff I 𝓘(ℝ) ∞ (d k) := (hχ k).sub hψ
  have hdc (k) : HasCompactSupport (d k) := (hχc k).sub hψc
  have heq (k) : compactLift g₀ (d k) (hd k) (hdc k) = a k - b :=
    compactLift_sub g₀ (χ k) ψ (hχ k) hψ (hχc k) hψc
  choose Rbound R hR using fun k =>
    scalarMetricCompactTest g₀ hg hlt hKD hb hpde (d k) (hd k) (hdc k)
  have hspace (k : ℕ) (r : ℝ) :
      Integrable (fun x => scalarH1ToL2 g₀ (V r) x * d k x) (μ r) ∧
      Integrable (fun x => (g (pTime r)).inner x
        (scalarGlobalGradient (g (pTime r)) (T (pTime r) (V r)) x)
        (gradFun (g (pTime r)) (d k) x)) (μ r) ∧
      Integrable (fun x => metricScalarAt (g (pTime r)) x *
        scalarH1ToL2 g₀ (V r) x * d k x) (μ r) ∧
      Integrable (fun x => F r x * d k x) (μ r) ∧
      |m k r| ≤ Q * ‖V r‖ * ‖a k - b‖ ∧
      |e k r| ≤ Q * ‖V r‖ * ‖a k - b‖ ∧
      |c k r| ≤ Q * ‖V r‖ * ‖a k - b‖ ∧
      |l k r| ≤ Q * ‖F r‖ * ‖a k - b‖ := by
    have hm := (hR k).2.1 (pTime r) (V r)
    have he := energy_physical g₀ g hb (d k) (hd k) (hdc k) (pTime r) (V r)
    have hl := load_physical g₀ g hb (d k) (hd k) (hdc k) (pTime r) (F r)
    refine ⟨hm.1, he.1, hm.2.2.1, hl.1, ?_, ?_, ?_, ?_⟩
    · change |∫ x, scalarH1ToL2 g₀ (V r) x * d k x ∂μ r| ≤ _
      rw [← hm.2.1, ← show compactLift g₀ (d k) (hd k) (hdc k) =
        smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ (d k) (hd k) (hdc k)⟩ from rfl,
        heq]
      exact (scalarMetricFamilyForms_bound g₀ g hb (pTime r) (V r) (a k - b)).1.trans
        (by gcongr)
    · change |∫ x, (g (pTime r)).inner x
          (scalarGlobalGradient (g (pTime r)) (T (pTime r) (V r)) x)
          (gradFun (g (pTime r)) (d k) x) ∂μ r| ≤ _
      rw [← he.2, ← show compactLift g₀ (d k) (hd k) (hdc k) =
        smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ (d k) (hd k) (hdc k)⟩ from rfl,
        heq]
      exact (scalarMetricFamilyForms_bound g₀ g hb (pTime r) (V r) (a k - b)).2.trans
        (by gcongr)
    · have hw (x : M) : |metricScalarAt (g (pTime r)) x * d k x| ≤ S * |d k x| := by
        by_cases hx : x ∈ L
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hs (pTime r) (pTime r).property x hx) (abs_nonneg _)
        · have hz : d k x = 0 := by
            dsimp only [d]
            rw [image_eq_zero_of_notMem_tsupport (fun hh => hx (hχL k hh)),
              image_eq_zero_of_notMem_tsupport (fun hh => hx (hψL hh)), sub_self]
          simp only [hz, mul_zero, abs_zero, le_refl]
      have hh := weighted_raw_compact_bound g₀ (g (pTime r)) (hb _ (pTime r).property)
        (scalarH1ToL2 g₀ (V r)) (d k) (hd k) (hdc k)
        (metricScalarAt (g (pTime r))) hm.2.2.1 hS hw
      rw [heq] at hh
      calc
        |c k r| ≤ S * A^2 * ‖scalarH1ToL2 g₀ (V r)‖ * ‖a k - b‖ := hh
        _ ≤ S * A^2 * ‖V r‖ * ‖a k - b‖ := by
          gcongr
          exact norm_scalarH1ToL2_apply_le g₀ (V r)
        _ ≤ Q * ‖V r‖ * ‖a k - b‖ := by gcongr
    · have hh := hl.2.2
      rw [heq] at hh
      exact hh.trans (by gcongr)
  have hpc : Continuous pTime := continuous_projIcc
  have hVm : AEStronglyMeasurable (fun r => (pTime r, V r)) ν :=
    hpc.aestronglyMeasurable.prodMk (Lp.memLp V).aestronglyMeasurable
  have hmm (k) : AEStronglyMeasurable (m k) ν := by
    have hh := (scalarMetricFamilyForms_continuous g₀ hg hKD hb).1.comp_aestronglyMeasurable
      (hpc.aestronglyMeasurable.prodMk
        ((Lp.memLp V).aestronglyMeasurable.prodMk
          (aestronglyMeasurable_const (b := compactLift g₀ (d k) (hd k) (hdc k)))))
    exact hh.congr (ae_of_all _ fun r => ((hR k).2.1 (pTime r) (V r)).2.1)
  have hem (k) : AEStronglyMeasurable (e k) ν := by
    have hh := (scalarMetricFamilyForms_continuous g₀ hg hKD hb).2.comp_aestronglyMeasurable
      (hpc.aestronglyMeasurable.prodMk
        ((Lp.memLp V).aestronglyMeasurable.prodMk
          (aestronglyMeasurable_const (b := compactLift g₀ (d k) (hd k) (hdc k)))))
    exact hh.congr (ae_of_all _ fun r =>
      (energy_physical g₀ g hb (d k) (hd k) (hdc k) (pTime r) (V r)).2)
  have hcm (k) : AEStronglyMeasurable (c k) ν := by
    have hh := ((hR k).2.2.1.comp_aestronglyMeasurable hVm).neg
    apply hh.congr (ae_of_all _ fun r => ?_)
    change -(R k (pTime r) (V r)) = c k r
    rw [((hR k).2.1 (pTime r) (V r)).2.2.2.1, neg_neg]
  have hlm (k) : AEStronglyMeasurable (l k) ν := by
    have hh := (scalarL2MetricFamilyMass_continuous g₀ g hb hg hKD).comp_aestronglyMeasurable
      (hpc.aestronglyMeasurable.prodMk
        ((Lp.memLp F).aestronglyMeasurable.prodMk
          (aestronglyMeasurable_const (b := scalarH1ToL2 g₀
            (compactLift g₀ (d k) (hd k) (hdc k))))))
    exact hh.congr (ae_of_all _ fun r =>
      (load_physical g₀ g hb (d k) (hd k) (hdc k) (pTime r) (F r)).2.1)
  have hvI : Integrable (fun r => ‖V r‖) ν :=
    (MemLp.integrable (by norm_num : (1 : ENNReal) ≤ 2) (Lp.memLp V)).norm
  have hfI : Integrable (fun r => ‖F r‖) ν :=
    (MemLp.integrable (by norm_num : (1 : ENNReal) ≤ 2) (Lp.memLp F)).norm
  have hδ : Tendsto (fun k => ‖a k - b‖) atTop (𝓝 0) := by
    simpa using (ha.sub (tendsto_const_nhds (x := b))).norm
  obtain ⟨hmI, hmL⟩ := l1_error_tendsto hvI Q hδ m hmm
    (fun k r => (hspace k r).2.2.2.2.1)
  obtain ⟨heI, heL⟩ := l1_error_tendsto hvI Q hδ e hem
    (fun k r => (hspace k r).2.2.2.2.2.1)
  obtain ⟨hcI, hcL⟩ := l1_error_tendsto hvI Q hδ c hcm
    (fun k r => (hspace k r).2.2.2.2.2.2.1)
  obtain ⟨hlI, hlL⟩ := l1_error_tendsto hfI Q hδ l hlm
    (fun k r => (hspace k r).2.2.2.2.2.2.2)
  refine ⟨hspace, fun k => ⟨hmI k, heI k, hcI k, hlI k⟩, hmL, heL, hcL, hlL, ?_⟩
  intro η hη
  obtain ⟨h1, ht1⟩ := weighted_l1_error m hmI hmL (deriv η) hη.continuous_deriv_one.continuousOn
  obtain ⟨h2, ht2⟩ := weighted_l1_error l hlI hlL η hη.continuous.continuousOn
  obtain ⟨h3, ht3⟩ := weighted_l1_error e heI heL η hη.continuous.continuousOn
  obtain ⟨h4, ht4⟩ := weighted_l1_error c hcI hcL η hη.continuous.continuousOn
  have hsplit (k r) : deriv η r * m k r + η r * (l k r - e k r - c k r) =
      deriv η r * m k r + ((η r * l k r - η r * e k r) - η r * c k r) := by ring
  refine ⟨fun k => ((h1 k).add (((h2 k).sub (h3 k)).sub (h4 k))).congr
    (ae_of_all _ fun r => (hsplit k r).symm), ?_⟩
  have hint (k) : (∫ r, deriv η r * m k r + η r * (l k r - e k r - c k r) ∂ν) =
      (∫ r, deriv η r * m k r ∂ν) +
        (((∫ r, η r * l k r ∂ν) - ∫ r, η r * e k r ∂ν) - ∫ r, η r * c k r ∂ν) := by
    calc
      _ = ∫ r, deriv η r * m k r + ((η r * l k r - η r * e k r) - η r * c k r) ∂ν :=
        integral_congr_ae (ae_of_all _ (hsplit k))
      _ = _ := by
        have h23 := integral_sub (h2 k) (h3 k)
        have h234 := integral_sub ((h2 k).sub (h3 k)) (h4 k)
        have hall := integral_add (h1 k) (((h2 k).sub (h3 k)).sub (h4 k))
        simp only [Pi.sub_apply] at h234 hall
        rw [h234, h23] at hall
        exact hall
  simp_rw [hint]
  simpa only [sub_zero, add_zero] using ht1.add ((ht2.sub ht3).sub ht4)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
