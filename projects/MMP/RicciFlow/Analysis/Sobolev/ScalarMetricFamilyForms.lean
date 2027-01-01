/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarH1MetricTransport
import RicciFlow.Analysis.Sobolev.ScalarMinimalForm
import DifferentialGeometry.Geometry.Metric.Family.Regularity.Gradient
import DifferentialGeometry.Analysis.Integration.Measure.Family.CompactSupportContinuity
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Sequences

/-!
# Scalar metric-family forms on a fixed native H¹ space

Canonical metric transport pulls physical mass and energy back to one native
completion. Uniform metric comparison and actual compact-core integral continuity
produce joint continuity of their evaluations in time and both native inputs.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private lemma abs_bilin_le_of_quadratic {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ v w, B v w = B w v)
    {K : ℝ} (hbound : ∀ v, |B v v| ≤ K * ‖v‖ ^ 2) (v w : V) :
    |B v w| ≤ K * ‖v‖ * ‖w‖ := by
  have hzero : ∀ x y : V, ‖x‖ = 0 → B x y = 0 := by
    intro x y hx
    have hxx : B x x = 0 := by
      have h := hbound x
      rw [hx] at h
      simpa using h
    have hxy : ⟪x, y⟫_ℝ = 0 := by
      have h := norm_inner_le_norm (𝕜 := ℝ) x y
      rw [hx, zero_mul] at h
      exact norm_le_zero_iff.mp h
    have hp : ∀ t : ℝ, 0 ≤ (K * ‖y‖ ^ 2 - B y y) * (t * t) +
        (-2 * B x y) * t + 0 := by
      intro t
      have h := (le_abs_self (B (x + t • y) (x + t • y))).trans
        (hbound (x + t • y))
      rw [norm_add_sq_real, hx, real_inner_smul_right, hxy, norm_smul,
        mul_pow, Real.norm_eq_abs, sq_abs] at h
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hB y x, hxx] at h
      nlinarith
    have hd := discrim_le_zero hp
    rw [discrim] at hd
    nlinarith [sq_nonneg (B x y)]
  by_cases hv : ‖v‖ = 0
  · rw [hzero v w hv, hv]
    simp
  by_cases hw : ‖w‖ = 0
  · rw [hB v w, hzero w v hw, hw]
    simp
  let u := ‖v‖⁻¹ • v
  let z := ‖w‖⁻¹ • w
  have hn : ‖v‖ ≠ 0 := hv
  have hm : ‖w‖ ≠ 0 := hw
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hn]
  have hz : ‖z‖ = 1 := by simp [z, norm_smul, hm]
  have hp := hbound (u + z)
  have hq := hbound (u - z)
  have he : B (u + z) (u + z) - B (u - z) (u - z) = 4 * B u z := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hB z u]
    ring
  have hab : |4 * B u z| ≤ K * (‖u + z‖ ^ 2 + ‖u - z‖ ^ 2) := by
    rw [← he]
    exact (abs_sub _ _).trans (by nlinarith)
  rw [parallelogram_law_with_norm ℝ u z, hu, hz] at hab
  have hub : |B u z| ≤ K := by rw [abs_mul] at hab; norm_num at hab; linarith
  have hvu : v = ‖v‖ • u := by simp [u, smul_smul, hn]
  have hwz : w = ‖w‖ • z := by simp [z, smul_smul, hm]
  calc
    |B v w| = ‖v‖ * ‖w‖ * |B u z| := by
      conv_lhs => rw [hvu, hwz]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_norm]
      ring
    _ ≤ K * ‖v‖ * ‖w‖ := by nlinarith [mul_nonneg (norm_nonneg v) (norm_nonneg w)]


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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- Physical scalar integration uses the native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- The chosen measurable structure is Borel. -/
private local instance : BorelSpace M := ⟨rfl⟩

/-- Physical scalar mass transported to the fixed native H¹ carrier. -/
def scalarMetricFamilyMass (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C) (t : K) :
    TensorH1Compl g₀ 0 0 →L[ℝ] TensorH1Compl g₀ 0 0 →L[ℝ] ℝ :=
  let j := (scalarH1ToL2 (g t.val)).comp
    (scalarH1MetricEquiv g₀ (g t.val) (hb t.val t.property)).toContinuousLinearMap
  (innerSL ℝ : Lp ℝ 2 (riemannianVolumeMeasure I M (g t.val)) →L[ℝ]
    Lp ℝ 2 (riemannianVolumeMeasure I M (g t.val)) →L[ℝ] ℝ).bilinearComp j j

/-- Physical scalar energy transported to the same fixed native H¹ carrier. -/
def scalarMetricFamilyEnergy (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C) (t : K) :
    TensorH1Compl g₀ 0 0 →L[ℝ] TensorH1Compl g₀ 0 0 →L[ℝ] ℝ :=
  let T := (scalarH1MetricEquiv g₀ (g t.val) (hb t.val t.property)).toContinuousLinearMap
  (scalarMinimalEnergy (g t.val)).bilinearComp T T

/-- Both transported physical pairings are symmetric. -/
theorem scalarMetricFamilyForms_symm (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (t : K) (a b : TensorH1Compl g₀ 0 0) :
    scalarMetricFamilyMass g₀ g hb t a b = scalarMetricFamilyMass g₀ g hb t b a ∧
    scalarMetricFamilyEnergy g₀ g hb t a b = scalarMetricFamilyEnergy g₀ g hb t b a := by
  constructor
  · dsimp [scalarMetricFamilyMass]
    exact real_inner_comm _ _
  · exact scalarMinimalEnergy_symm _ _ _

/-- The sum is exactly the transported native norm and has both uniform comparisons. -/
theorem scalarMetricFamilyForms_norm (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (t : K) (a : TensorH1Compl g₀ 0 0) :
    let m := scalarMetricFamilyMass g₀ g hb t a a
    let e := scalarMetricFamilyEnergy g₀ g hb t a a
    let T := scalarH1MetricEquiv g₀ (g t.val) (hb t.val t.property)
    let L := Real.sqrt (C ^ Module.finrank ℝ E) * C
    0 ≤ m ∧ 0 ≤ e ∧ m + e = ‖T a‖ ^ 2 ∧
      m + e ≤ L * ‖a‖ ^ 2 ∧ ‖a‖ ^ 2 ≤ L * (m + e) := by
  dsimp only
  let T := scalarH1MetricEquiv g₀ (g t.val) (hb t.val t.property)
  have he : scalarMetricFamilyMass g₀ g hb t a a + scalarMetricFamilyEnergy g₀ g hb t a a =
      ‖T a‖ ^ 2 := by
    change ⟪scalarH1ToL2 (g t.val) (T a), scalarH1ToL2 (g t.val) (T a)⟫_ℝ +
      scalarMinimalEnergy (g t.val) (T a) (T a) = _
    rw [real_inner_self_eq_norm_sq, norm_scalarH1ToL2_sq_add_scalarMinimalEnergy]
  refine ⟨?_, scalarMinimalEnergy_nonneg _ _, he, ?_, ?_⟩
  · dsimp [scalarMetricFamilyMass]
    exact real_inner_self_nonneg
  · rw [he]
    exact (scalarH1MetricEquiv_norm_sq_le g₀ (g t.val) (hb t.val t.property)).1 a
  · rw [he]
    simpa only [T, ContinuousLinearEquiv.symm_apply_apply] using
      (scalarH1MetricEquiv_norm_sq_le g₀ (g t.val) (hb t.val t.property)).2 (T a)

/-- The physical mass and energy have uniform bilinear bounds on the fixed carrier. -/
theorem scalarMetricFamilyForms_bound (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (t : K) (a b : TensorH1Compl g₀ 0 0) :
    |scalarMetricFamilyMass g₀ g hb t a b| ≤
      Real.sqrt (C ^ Module.finrank ℝ E) * C * ‖a‖ * ‖b‖ ∧
    |scalarMetricFamilyEnergy g₀ g hb t a b| ≤
      Real.sqrt (C ^ Module.finrank ℝ E) * C * ‖a‖ * ‖b‖ := by
  constructor
  · apply abs_bilin_le_of_quadratic (scalarMetricFamilyMass g₀ g hb t).toLinearMap₁₂
      (fun x y => (scalarMetricFamilyForms_symm g₀ g hb t x y).1) ?_ a b
    intro x
    have hn := scalarMetricFamilyForms_norm g₀ g hb t x
    change |scalarMetricFamilyMass g₀ g hb t x x| ≤ _
    rw [abs_of_nonneg hn.1]
    linarith [hn.2.1, hn.2.2.2.1]
  · apply abs_bilin_le_of_quadratic (scalarMetricFamilyEnergy g₀ g hb t).toLinearMap₁₂
      (fun x y => (scalarMetricFamilyForms_symm g₀ g hb t x y).2) ?_ a b
    intro x
    have hn := scalarMetricFamilyForms_norm g₀ g hb t x
    change |scalarMetricFamilyEnergy g₀ g hb t x x| ≤ _
    rw [abs_of_nonneg hn.2.1]
    linarith [hn.1, hn.2.2.2.1]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma gradient_pair_support (q : SmoothRiemannianMetric I M) (f h : M → ℝ) :
    support (fun x => q.inner x (gradFun q f x) (gradFun q h x)) ⊆ tsupport f := by
  intro x hx
  by_contra hn
  have hz : gradFun q f x = 0 := by
    by_contra hne
    exact hn (support_gradFun_subset q f hne)
  exact hx (by change q.inner x (gradFun q f x) (gradFun q h x) = 0; rw [hz]; simp)

/-- The transported compact core retains its actual mass and gradient integrals. -/
theorem scalarMetricFamilyForms_core (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (f h : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hfc : HasCompactSupport f) (hhc : HasCompactSupport h) (t : K) :
    let a := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ f hf hfc⟩
    let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ h hh hhc⟩
    Integrable (fun x => f x * h x) (riemannianVolumeMeasure I M (g t.val)) ∧
    Integrable (fun x => (g t.val).inner x (gradFun (g t.val) f x) (gradFun (g t.val) h x))
      (riemannianVolumeMeasure I M (g t.val)) ∧
    scalarMetricFamilyMass g₀ g hb t a b =
      ∫ x, f x * h x ∂riemannianVolumeMeasure I M (g t.val) ∧
    scalarMetricFamilyEnergy g₀ g hb t a b =
      ∫ x, (g t.val).inner x (gradFun (g t.val) f x) (gradFun (g t.val) h x)
        ∂riemannianVolumeMeasure I M (g t.val) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t.val)
  refine ⟨(hf.continuous.mul hh.continuous).integrable_of_hasCompactSupport hfc.mul_right,
    ?_, ?_, ?_⟩
  · have hc := TangentBundle.continuous_g_inner_of_smooth_sections (g t.val)
      (gradG (g t.val) ⟨f, hf⟩) (gradG (g t.val) ⟨h, hh⟩)
    exact hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hfc (gradient_pair_support (g t.val) f h))
  · change ⟪scalarH1ToL2 (g t.val) (scalarH1MetricEquiv g₀ (g t.val)
        (hb t.val t.property) (smoothToTensorH1Compl g₀ 0 0
          ⟨SmoothCcTensor.ofScalar g₀ f hf hfc⟩)),
      scalarH1ToL2 (g t.val) (scalarH1MetricEquiv g₀ (g t.val)
        (hb t.val t.property) (smoothToTensorH1Compl g₀ 0 0
          ⟨SmoothCcTensor.ofScalar g₀ h hh hhc⟩))⟫_ℝ = _
    rw [scalarH1MetricEquiv_ofScalar, scalarH1MetricEquiv_ofScalar,
      scalarH1ToL2_smoothToTensorH1Compl, scalarH1ToL2_smoothToTensorH1Compl, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 (g t.val)
        (SmoothCcTensor.ofScalar (g t.val) f hf hfc) 2),
      MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 (g t.val)
        (SmoothCcTensor.ofScalar (g t.val) h hh hhc) 2)] with x hx hy
    simp only [SmoothCcTensor.scalar0_ofScalar, Real.inner_apply] at hx hy ⊢
    simp only [hx, hy]
  · change scalarMinimalEnergy (g t.val)
      (scalarH1MetricEquiv g₀ (g t.val) (hb t.val t.property)
        (smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ f hf hfc⟩))
      (scalarH1MetricEquiv g₀ (g t.val) (hb t.val t.property)
        (smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ h hh hhc⟩)) = _
    rw [scalarH1MetricEquiv_ofScalar, scalarH1MetricEquiv_ofScalar,
      scalarMinimalEnergy_smoothToTensorH1Compl]
    simp only [SmoothCcTensor.scalar0_ofScalar]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma gradient_pair_joint {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h) :
    ContinuousOn (fun p : ℝ × M => (g p.1).inner p.2
      (gradFun (g p.1) f p.2) (gradFun (g p.1) h p.2))
      (D.regular ×ˢ (univ : Set M)) := by
  have hgf := hg.gradient_joint_contMDiffOn (hf.comp contMDiff_snd).contMDiffOn
  have hgh := hg.gradient_joint_contMDiffOn (hh.comp contMDiff_snd).contMDiffOn
  intro p hp
  have hn := (D.regular_isOpen.prod isOpen_univ).mem_nhds hp
  have hm := hg.metricCLMSmoothAt (x := p.2) (D.regular_isOpen.mem_nhds hp.1)
  have ht := ContMDiffAt.clm_bundle_apply₂
    (E₁ := fun x : M => TangentSpace I x) (E₂ := fun x : M => TangentSpace I x)
    (E₃ := fun _ : M => ℝ) hm ((hgf p hp).contMDiffAt hn) ((hgh p hp).contMDiffAt hn)
  rw [Bundle.contMDiffAt_totalSpace] at ht
  exact ht.2.continuousAt.continuousWithinAt

omit [I.Boundaryless] in
private lemma core_integrals_continuous {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    (f h : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hfc : HasCompactSupport f) :
    ContinuousOn (fun t => ∫ x, f x * h x ∂riemannianVolumeMeasure I M (g t)) D.regular ∧
    ContinuousOn (fun t => ∫ x, (g t).inner x (gradFun (g t) f x) (gradFun (g t) h x)
      ∂riemannianVolumeMeasure I M (g t)) D.regular := by
  have hgram := fun α i j => (hg.chartGramMatrix_continuousOn_carrier α i j).mono
    (prod_mono D.regular_subset Subset.rfl)
  constructor
  · apply continuousOn_integral_riemannianVolumeMeasure_of_compact_support g hgram
      (fun _ x => f x * h x)
      ((hf.continuous.mul hh.continuous).comp continuous_snd).continuousOn hfc
    intro t ht x hx
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  · apply continuousOn_integral_riemannianVolumeMeasure_of_compact_support g hgram
      (fun t x => (g t).inner x (gradFun (g t) f x) (gradFun (g t) h x))
      (gradient_pair_joint hg hf hh) hfc
    intro t ht x hx
    by_contra hn
    exact hx (gradient_pair_support (g t) f h hn)

/-- Joint continuity is derived from physical compact-core integrals and uniform metric bounds. -/
theorem scalarMetricFamilyForms_continuous (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {K : Set ℝ} (hKD : K ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C) :
    Continuous (fun p : K × (TensorH1Compl g₀ 0 0 × TensorH1Compl g₀ 0 0) =>
      scalarMetricFamilyMass g₀ g hb p.1 p.2.1 p.2.2) ∧
    Continuous (fun p : K × (TensorH1Compl g₀ 0 0 × TensorH1Compl g₀ 0 0) =>
      scalarMetricFamilyEnergy g₀ g hb p.1 p.2.1 p.2.2) := by
  constructor
  · apply continuous_bilin_of_dense (scalarMetricFamilyMass g₀ g hb)
      (fun t a b => (scalarMetricFamilyForms_bound g₀ g hb t a b).1)
      (dense_scalar_lifts_tensorH1Compl g₀)
    rintro a ⟨f, hf, hfc, rfl⟩ b ⟨h, hh, hhc, rfl⟩
    have hc := (core_integrals_continuous hg f h hf hh hfc).1.comp_continuous
      continuous_subtype_val (fun t : K => hKD t.property)
    exact hc.congr (fun t => (scalarMetricFamilyForms_core g₀ g hb f h hf hh hfc hhc t).2.2.1.symm)
  · apply continuous_bilin_of_dense (scalarMetricFamilyEnergy g₀ g hb)
      (fun t a b => (scalarMetricFamilyForms_bound g₀ g hb t a b).2)
      (dense_scalar_lifts_tensorH1Compl g₀)
    rintro a ⟨f, hf, hfc, rfl⟩ b ⟨h, hh, hhc, rfl⟩
    have hc := (core_integrals_continuous hg f h hf hh hfc).2.comp_continuous
      continuous_subtype_val (fun t : K => hKD t.property)
    exact hc.congr (fun t =>
      (scalarMetricFamilyForms_core g₀ g hb f h hf hh hfc hhc t).2.2.2.symm)

/-- Restrictions to existing relative domains retain joint continuity and metric transport. -/
theorem scalarMetricFamilyForms_relative (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {K : Set ℝ} (hKD : K ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C) (O : Set M) :
    (∀ t : K, (scalarH1MetricEquiv g₀ (g t.val) (hb t.val t.property)) ''
      (scalarRelativeFormDomain g₀ O : Set (TensorH1Compl g₀ 0 0)) =
      (scalarRelativeFormDomain (g t.val) O : Set (TensorH1Compl (g t.val) 0 0))) ∧
    Continuous (fun p : K × (scalarRelativeFormDomain g₀ O × scalarRelativeFormDomain g₀ O) =>
      scalarMetricFamilyMass g₀ g hb p.1 p.2.1.val p.2.2.val) ∧
    Continuous (fun p : K × (scalarRelativeFormDomain g₀ O × scalarRelativeFormDomain g₀ O) =>
      scalarMetricFamilyEnergy g₀ g hb p.1 p.2.1.val p.2.2.val) := by
  have hc := scalarMetricFamilyForms_continuous g₀ hg hKD hb
  have hi : Continuous (fun p : K ×
      (scalarRelativeFormDomain g₀ O × scalarRelativeFormDomain g₀ O) =>
        (p.1, (p.2.1.val, p.2.2.val))) := by fun_prop
  refine ⟨fun t => scalarH1MetricEquiv_relative g₀ (g t.val) (hb t.val t.property) O, ?_, ?_⟩
  · exact hc.1.comp (f := fun p : K ×
      (scalarRelativeFormDomain g₀ O × scalarRelativeFormDomain g₀ O) =>
        (p.1, (p.2.1.val, p.2.2.val))) hi
  · exact hc.2.comp (f := fun p : K ×
      (scalarRelativeFormDomain g₀ O × scalarRelativeFormDomain g₀ O) =>
        (p.1, (p.2.1.val, p.2.2.val))) hi

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
