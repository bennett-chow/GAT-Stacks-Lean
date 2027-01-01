/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarFiniteEnergyBalance
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Moving physical mass against a compact scalar test

The native curvature load is derived from the actual volume variation and a fixed
compact test. The same native carrier is used at the closed slab endpoints.
-/

noncomputable section
open Filter Set MeasureTheory Function
open scoped Topology ENNReal InnerProductSpace RealInnerProductSpace

section LinearTime
variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace P]

private lemma continuous_linear_of_dense (L : P → V →L[ℝ] ℝ) {C : ℝ}
    (hb : ∀ t a, |L t a| ≤ C * ‖a‖) {s : Set V} (hs : Dense s)
    (hc : ∀ a ∈ s, Continuous (fun t => L t a)) :
    Continuous (fun p : P × V => L p.1 p.2) := by
  have hfixed (a : V) : Continuous (fun t => L t a) := by
    obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp (hs a)
    have hz : Tendsto (fun n => C * ‖x n - a‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul (hlim.sub (tendsto_const_nhds (x := a))).norm
    have hu : TendstoUniformly (fun n t => L t (x n)) (fun t => L t a) atTop := by
      apply Metric.tendstoUniformly_iff.mpr
      intro ε hε
      filter_upwards [hz.eventually (gt_mem_nhds hε)] with n hn t
      rw [Real.dist_eq, abs_sub_comm, ← map_sub]
      exact (hb t (x n - a)).trans_lt hn
    exact hu.continuous (Eventually.of_forall (fun n => hc (x n) (hx n))).frequently
  apply continuous_iff_continuousAt.mpr
  intro p
  have hz : Tendsto (fun q : P × V => C * ‖q.2 - p.2‖) (𝓝 p) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      ((continuous_snd.tendsto p).sub (tendsto_const_nhds (x := p.2))).norm
  have hd : Tendsto (fun q : P × V => L q.1 q.2 - L q.1 p.2) (𝓝 p) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ hz
    intro q
    simpa only [Real.norm_eq_abs, ← map_sub] using hb q.1 (q.2 - p.2)
  change Tendsto _ (𝓝 p) (𝓝 _)
  simpa using hd.add (((hfixed p.2).comp continuous_fst).tendsto p)

private def interval_linear (L : ℝ → V →L[ℝ] ℝ)
    (hc : ∀ a, Continuous (fun r => L r a)) {C : ℝ}
    (hb : ∀ r a, |L r a| ≤ C * ‖a‖) (s t : ℝ) : V →L[ℝ] ℝ := by
  let F : V →ₗ[ℝ] ℝ :=
    { toFun := fun a => ∫ r in s..t, L r a
      map_add' := by
        intro a b
        simp only [map_add]
        exact intervalIntegral.integral_add ((hc a).intervalIntegrable _ _)
          ((hc b).intervalIntegrable _ _)
      map_smul' := by
        intro c a
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]
        exact intervalIntegral.integral_const_mul c _ }
  apply F.mkContinuous (C * |t - s|)
  intro a
  change ‖∫ r in s..t, L r a‖ ≤ _
  calc
    _ ≤ (C * ‖a‖) * |t - s| := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun r _ => by simpa only [Real.norm_eq_abs] using hb r a)
    _ = (C * |t - s|) * ‖a‖ := by ring

private lemma linear_curve_deriv (L : ℝ → V →L[ℝ] ℝ)
    (hc : Continuous (fun p : ℝ × V => L p.1 p.2))
    {S : Set ℝ} {t d : ℝ} {X : ℝ → V} {Xd : V}
    (hX : HasDerivWithinAt X Xd S t)
    (hL : HasDerivWithinAt (fun r => L r (X t)) d S t) :
    HasDerivWithinAt (fun r => L r (X r)) (L t Xd + d) S t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hX hL ⊢
  have htime : Tendsto (fun r : ℝ => r) (𝓝[S \ {t}] t) (𝓝 t) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := (hc.tendsto (t, Xd)).comp (htime.prodMk_nhds hX)
  have he (r : ℝ) : slope (fun u => L u (X u)) t r =
      L r (slope X t r) + slope (fun u => L u (X t)) t r := by
    simp only [slope_def_module, map_smul, map_sub, smul_eq_mul]
    ring
  simpa only [Function.comp_def, ← he] using hh.add hL
private lemma derivative_of_interval_identity {lo hi : ℝ} (hlt : lo < hi)
    (L R : Icc lo hi → V →L[ℝ] ℝ)
    (hR : Continuous (fun p : Icc lo hi × V => R p.1 p.2))
    (hftc : ∀ a s t (hs : s ∈ Icc lo hi) (ht : t ∈ Icc lo hi),
      L ⟨t, ht⟩ a - L ⟨s, hs⟩ a = ∫ r in s..t, R (projIcc lo hi hlt.le r) a)
    (a : V) (t : ℝ) (ht : t ∈ Icc lo hi) :
    HasDerivWithinAt (fun r => L (projIcc lo hi hlt.le r) a)
      (R ⟨t, ht⟩ a) (Icc lo hi) t := by
  have hc : Continuous (fun r => R (projIcc lo hi hlt.le r) a) :=
    hR.comp ((continuous_projIcc (h := hlt.le)).prodMk continuous_const)
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable lo t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add
      (L ⟨lo, left_mem_Icc.mpr hlt.le⟩ a)
  rw [projIcc_of_mem hlt.le ht] at hd
  apply hd.hasDerivWithinAt.congr_of_mem _ ht
  intro r hr
  rw [projIcc_of_mem hlt.le hr]
  have hh := hftc a lo r (left_mem_Icc.mpr hlt.le) hr
  linarith

end LinearTime

private lemma lp_square {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {μ : Measure α} (f : Lp V 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private lemma holder_mixed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure ℝ} (η : Lp ℝ 2 μ) (f : Lp V 2 μ) :
    (∫ x, ‖η x‖ * ‖f x‖ ∂μ) ≤ ‖η‖ * ‖f‖ := by
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (show MemLp (fun x => ‖η x‖) (ENNReal.ofReal 2) μ by simpa using (Lp.memLp η).norm)
    (show MemLp (fun x => ‖f x‖) (ENNReal.ofReal 2) μ by simpa using (Lp.memLp f).norm)
  have hroot (r : ℝ) (hr : 0 ≤ r) : (r ^ 2) ^ ((2 : ℝ)⁻¹) = r := by
    rw [show (2 : ℝ)⁻¹ = (1/2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq hr]
  simpa only [norm_norm, Real.rpow_two, one_div, lp_square,
    hroot _ (norm_nonneg _)] using hh

private lemma exists_weighted_load {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (R : ℝ → V →L[ℝ] ℝ)
    (hc : Continuous (fun p : ℝ × V => R p.1 p.2)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ r a, |R r a| ≤ B * ‖a‖) (μ : Measure ℝ) (η : Lp ℝ 2 μ) :
    ∃ ℓ : Lp V 2 μ →L[ℝ] ℝ, ∀ f : Lp V 2 μ,
      Integrable (fun r => η r * R r (f r)) μ ∧
      ℓ f = ∫ r, η r * R r (f r) ∂μ ∧ |ℓ f| ≤ B * ‖η‖ * ‖f‖ := by
  have hmeas (f : Lp V 2 μ) : AEStronglyMeasurable (fun r => η r * R r (f r)) μ :=
    (Lp.memLp η).aestronglyMeasurable.mul (hc.comp_aestronglyMeasurable
      (continuous_id.aestronglyMeasurable.prodMk (Lp.memLp f).aestronglyMeasurable))
  have hpoint (f : Lp V 2 μ) (r : ℝ) : ‖η r * R r (f r)‖ ≤ B * (‖η r‖ * ‖f r‖) := by
    rw [norm_mul, Real.norm_eq_abs (R r (f r))]
    calc
      _ ≤ ‖η r‖ * (B * ‖f r‖) := mul_le_mul_of_nonneg_left (hb r (f r)) (norm_nonneg _)
      _ = _ := by ring
  have hi (f : Lp V 2 μ) : Integrable (fun r => η r * R r (f r)) μ := by
    apply (((Lp.memLp η).norm.integrable_mul (Lp.memLp f).norm).const_mul B).mono' (hmeas f)
    exact ae_of_all _ (hpoint f)
  have hbound (f : Lp V 2 μ) : |∫ r, η r * R r (f r) ∂μ| ≤ B * ‖η‖ * ‖f‖ := by
    calc
      _ ≤ ∫ r, ‖η r * R r (f r)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ r, B * (‖η r‖ * ‖f r‖) ∂μ := integral_mono (hi f).norm
        (((Lp.memLp η).norm.integrable_mul (Lp.memLp f).norm).const_mul B) (hpoint f)
      _ = B * (∫ r, ‖η r‖ * ‖f r‖ ∂μ) := integral_const_mul _ _
      _ ≤ B * (‖η‖ * ‖f‖) := mul_le_mul_of_nonneg_left (holder_mixed η f) hB
      _ = _ := by ring
  let L : Lp V 2 μ →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ r, η r * R r (f r) ∂μ
      map_add' := by
        intro f k
        rw [← integral_add (hi f) (hi k)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f k] with r hr
        simp only [hr, Pi.add_apply, map_add, mul_add]
      map_smul' := by
        intro c f
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c f] with r hr
        simp only [hr, Pi.smul_apply, map_smul, smul_eq_mul]
        ring }
  let ℓ := L.mkContinuous (B * ‖η‖) (fun f => hbound f)
  exact ⟨ℓ, fun f => ⟨hi f, rfl, hbound f⟩⟩

open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- Physical scalar integration uses the native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- The scalar measurable structure is Borel. -/
private local instance : BorelSpace M := ⟨rfl⟩

private def volumeRate (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) (x : M) : ℝ :=
  (1 / 2) * traceTimeDerivMetric (I := I) g t x

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma rate_joint {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) :
    ContinuousOn (fun p : ℝ × M => volumeRate g p.1 p.2) (D.regular ×ˢ univ) := by
  have hgram (α : M) (i j : Fin (Module.finrank ℝ E)) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) α p.2 i j)
        (D.regular ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
    apply chartGramMatrix_joint_contMDiffOn g D.regular
    intro p hp
    exact (hg.metricCLMSmoothAt (t := p.1) (x := p.2)
      (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt
  exact continuousOn_const.mul
    (continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn
      (I := I) (g := g) D.regular_isOpen hgram)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma rate_slice {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) {t : ℝ} (ht : t ∈ D.regular) :
    Continuous (volumeRate g t) := by
  have hs : Continuous (fun x : M => (t, x)) := continuous_const.prodMk continuous_id
  exact ContinuousOn.comp_continuous
    (g := fun p : ℝ × M => volumeRate g p.1 p.2)
    (f := fun x : M => (t, x)) (s := D.regular ×ˢ (univ : Set M))
    (rate_joint hg) hs (fun x => ⟨ht, mem_univ x⟩)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma rate_compact_bound {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {lo hi : ℝ} (hKD : Icc lo hi ⊆ D.regular) {ψ : M → ℝ} (hψc : HasCompactSupport ψ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (t : Icc lo hi) (x : M),
      |volumeRate g t x * ψ x| ≤ S * |ψ x| := by
  obtain ⟨S, hS⟩ := (isCompact_Icc.prod hψc).exists_bound_of_continuousOn
    ((rate_joint hg).mono (prod_mono hKD (subset_univ _)))
  refine ⟨max 0 S, le_max_left _ _, ?_⟩
  intro t x
  by_cases hx : x ∈ tsupport ψ
  · rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (show |volumeRate g t x| ≤ S from hS (t, x) ⟨t.property, hx⟩).trans
      (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx]
    simp

private def scalarAt (g₀ q : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g₀ q C) :
    TensorH1Compl g₀ 0 0 →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M q) :=
  (scalarH1ToL2 q).comp (scalarH1MetricEquiv g₀ q hb).toContinuousLinearMap

private lemma scalarAt_ae (g₀ q : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g₀ q C) (a : TensorH1Compl g₀ 0 0) :
    (fun x => scalarAt g₀ q hb a x) =ᵐ[riemannianVolumeMeasure I M q]
      (fun x => scalarH1ToL2 g₀ a x) :=
  (scalarH1MetricEquiv_ae g₀ q hb a).2

private lemma scalarAt_core (g₀ q : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g₀ q C)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) :
    (fun x => scalarAt g₀ q hb
      (smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ f hf hfc⟩) x) =ᵐ[
        riemannianVolumeMeasure I M q] f := by
  dsimp only [scalarAt, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [scalarH1MetricEquiv_ofScalar, scalarH1ToL2_smoothToTensorH1Compl]
  simpa only [SmoothCcTensor.scalar0_ofScalar] using
    (SmoothCcTensor.memLp_scalar0 q (SmoothCcTensor.ofScalar q f hf hfc) 2).coeFn_toLp

private lemma scalarAt_bound (g₀ q : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g₀ q C) (a : TensorH1Compl g₀ 0 0) :
    ‖scalarAt g₀ q hb a‖ ≤ (Real.sqrt (C ^ Module.finrank ℝ E) * C + 1) * ‖a‖ := by
  let L := Real.sqrt (C ^ Module.finrank ℝ E) * C
  have hL : 0 ≤ L := mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hb.1)
  apply (norm_scalarH1ToL2_apply_le q _).trans
  have hsq := (scalarH1MetricEquiv_norm_sq_le g₀ q hb).1 a
  have hsq' : ‖scalarH1MetricEquiv g₀ q hb a‖ ^ 2 ≤ ((L + 1) * ‖a‖) ^ 2 := by
    calc
      _ ≤ L * ‖a‖ ^ 2 := hsq
      _ ≤ (L + 1) ^ 2 * ‖a‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg L]) (sq_nonneg _)
      _ = _ := by ring
  change ‖scalarH1MetricEquiv g₀ q hb a‖ ≤ (L + 1) * ‖a‖
  nlinarith [norm_nonneg (scalarH1MetricEquiv g₀ q hb a),
    mul_nonneg (by linarith : 0 ≤ L + 1) (norm_nonneg a)]

private def scalarPair (g₀ q : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g₀ q C)
    (w : M → ℝ) (hw : MemLp w 2 (riemannianVolumeMeasure I M q)) :
    TensorH1Compl g₀ 0 0 →L[ℝ] ℝ :=
  (innerSL ℝ (hw.toLp w)).comp (scalarAt g₀ q hb)

private lemma scalarPair_physical (g₀ q : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g₀ q C)
    (w : M → ℝ) (hw : MemLp w 2 (riemannianVolumeMeasure I M q))
    (a : TensorH1Compl g₀ 0 0) :
    Integrable (fun x => scalarH1ToL2 g₀ a x * w x) (riemannianVolumeMeasure I M q) ∧
    scalarPair g₀ q hb w hw a =
      ∫ x, scalarH1ToL2 g₀ a x * w x ∂riemannianVolumeMeasure I M q := by
  have he : (fun x => scalarAt g₀ q hb a x * hw.toLp w x) =ᵐ[
      riemannianVolumeMeasure I M q] (fun x => scalarH1ToL2 g₀ a x * w x) := by
    filter_upwards [scalarAt_ae g₀ q hb a, hw.coeFn_toLp] with x hx hy
    rw [hx, hy]
  refine ⟨((Lp.memLp _).integrable_mul (Lp.memLp _)).congr he, ?_⟩
  change ⟪hw.toLp w, scalarAt g₀ q hb a⟫_ℝ = _
  rw [L2.inner_def]
  simpa only [Real.inner_apply, mul_comm] using integral_congr_ae he

private lemma scalarPair_core (g₀ q : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) g₀ q C)
    (w : M → ℝ) (hw : MemLp w 2 (riemannianVolumeMeasure I M q))
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) :
    scalarPair g₀ q hb w hw
      (smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ f hf hfc⟩) =
      ∫ x, f x * w x ∂riemannianVolumeMeasure I M q := by
  change ⟪hw.toLp w, scalarAt g₀ q hb _⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [scalarAt_core g₀ q hb f hf hfc, hw.coeFn_toLp] with x hx hy
  simp only [Real.inner_apply, hx, hy, mul_comm]

private lemma mass_physical (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hψc : HasCompactSupport ψ)
    (t : K) (a : TensorH1Compl g₀ 0 0) :
    Integrable (fun x => scalarH1ToL2 g₀ a x * ψ x) (riemannianVolumeMeasure I M (g t)) ∧
    scalarMetricFamilyMass g₀ g hb t a
      (smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩) =
      ∫ x, scalarH1ToL2 g₀ a x * ψ x ∂riemannianVolumeMeasure I M (g t) := by
  let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
  have he : (fun x => scalarAt g₀ (g t) (hb t t.property) b x *
      scalarAt g₀ (g t) (hb t t.property) a x) =ᵐ[riemannianVolumeMeasure I M (g t)]
      (fun x => scalarH1ToL2 g₀ a x * ψ x) := by
    filter_upwards [scalarAt_ae g₀ (g t) (hb t t.property) a,
      scalarAt_core g₀ (g t) (hb t t.property) ψ hψ hψc] with x hx hy
    rw [hx, hy, mul_comm]
  refine ⟨((Lp.memLp _).integrable_mul (Lp.memLp _)).congr he, ?_⟩
  change ⟪scalarAt g₀ (g t) (hb t t.property) a,
    scalarAt g₀ (g t) (hb t t.property) b⟫_ℝ = _
  rw [L2.inner_def]
  simpa only [Real.inner_apply, mul_comm] using integral_congr_ae he

omit [I.Boundaryless] in
private lemma rate_weight_memLp {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {t : ℝ} (ht : t ∈ D.regular) {ψ : M → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hψc : HasCompactSupport ψ) :
    MemLp (fun x => volumeRate g t x * ψ x) 2 (riemannianVolumeMeasure I M (g t)) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
  exact ((rate_slice hg ht).mul hψ.continuous).memLp_of_hasCompactSupport hψc.mul_left

private lemma rate_load_bound (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi C S : ℝ}
    (hKD : Icc lo hi ⊆ D.regular)
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hψc : HasCompactSupport ψ)
    (hS : 0 ≤ S) (hbound : ∀ (t : Icc lo hi) x, |volumeRate g t x * ψ x| ≤ S * |ψ x|)
    (t : Icc lo hi) (a : TensorH1Compl g₀ 0 0) :
    let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
    let L := Real.sqrt (C ^ Module.finrank ℝ E) * C + 1
    |scalarPair g₀ (g t) (hb t t.property) (fun x => volumeRate g t x * ψ x)
      (rate_weight_memLp hg (hKD t.property) hψ hψc) a| ≤ (S * L ^ 2 * ‖b‖) * ‖a‖ := by
  dsimp only
  let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
  let L := Real.sqrt (C ^ Module.finrank ℝ E) * C + 1
  let w := (rate_weight_memLp hg (hKD t.property) hψ hψc).toLp
    (fun x => volumeRate g t x * ψ x)
  have hL : 0 ≤ L := add_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans (hb t t.property).1)) zero_le_one
  have hw : ‖w‖ ≤ S * ‖scalarAt g₀ (g t) (hb t t.property) b‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(rate_weight_memLp hg (hKD t.property) hψ hψc).coeFn_toLp,
      scalarAt_core g₀ (g t) (hb t t.property) ψ hψ hψc] with x hx hy
    change scalarAt g₀ (g t) (hb t t.property) b x = ψ x at hy
    change w x = volumeRate g t x * ψ x at hx
    simpa only [Real.norm_eq_abs, hx, hy] using hbound t x
  change |⟪w, scalarAt g₀ (g t) (hb t t.property) a⟫_ℝ| ≤ _
  calc
    _ ≤ ‖w‖ * ‖scalarAt g₀ (g t) (hb t t.property) a‖ := abs_real_inner_le_norm _ _
    _ ≤ (S * (L * ‖b‖)) * (L * ‖a‖) := mul_le_mul
      (hw.trans (mul_le_mul_of_nonneg_left (scalarAt_bound _ _ _ b) hS))
      (scalarAt_bound _ _ _ a) (norm_nonneg _) (mul_nonneg hS (mul_nonneg hL (norm_nonneg b)))
    _ = _ := by ring


private def rateLoad (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi C : ℝ} (hKD : Icc lo hi ⊆ D.regular)
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hψc : HasCompactSupport ψ)
    (t : Icc lo hi) : TensorH1Compl g₀ 0 0 →L[ℝ] ℝ :=
  scalarPair g₀ (g t) (hb t t.property) (fun x => volumeRate g t x * ψ x)
    (rate_weight_memLp hg (hKD t.property) hψ hψc)

private lemma rateLoad_core (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi C : ℝ} (hKD : Icc lo hi ⊆ D.regular)
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hψc : HasCompactSupport ψ)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f)
    (t : Icc lo hi) :
    rateLoad g₀ hg hKD hb ψ hψ hψc t
      (smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ f hf hfc⟩) =
      ∫ x, f x * (volumeRate g t x * ψ x) ∂riemannianVolumeMeasure I M (g t) :=
  scalarPair_core _ _ _ _ _ f hf hfc

private lemma rateLoad_continuous (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi C B : ℝ} (hKD : Icc lo hi ⊆ D.regular)
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hψc : HasCompactSupport ψ)
    (hB : ∀ t a, |rateLoad g₀ hg hKD hb ψ hψ hψc t a| ≤ B * ‖a‖) :
    Continuous (fun p : Icc lo hi × TensorH1Compl g₀ 0 0 =>
      rateLoad g₀ hg hKD hb ψ hψ hψc p.1 p.2) := by
  apply continuous_linear_of_dense _ hB (dense_scalar_lifts_tensorH1Compl g₀)
  rintro a ⟨f, hf, hfc, rfl⟩
  have hgram := fun α i j => (hg.chartGramMatrix_continuousOn_carrier α i j).mono
    (prod_mono D.regular_subset Subset.rfl)
  have hc : ContinuousOn (fun t => ∫ x, f x * (volumeRate g t x * ψ x)
      ∂riemannianVolumeMeasure I M (g t)) D.regular := by
    apply continuousOn_integral_riemannianVolumeMeasure_of_compact_support g hgram
      (fun t x => f x * (volumeRate g t x * ψ x))
      (((hf.continuous.comp continuous_snd).continuousOn).mul
        ((rate_joint hg).mul (hψ.continuous.comp continuous_snd).continuousOn)) hψc
    intro t ht x hx
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
  exact (hc.comp_continuous continuous_subtype_val (fun t => hKD t.property)).congr
    (fun t => (rateLoad_core g₀ hg hKD hb ψ hψ hψc f hf hfc t).symm)

private lemma rateLoad_physical (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi C : ℝ} (hKD : Icc lo hi ⊆ D.regular)
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hψc : HasCompactSupport ψ)
    (t : Icc lo hi) (a : TensorH1Compl g₀ 0 0) :
    Integrable (fun x => metricScalarAt (g t) x * scalarH1ToL2 g₀ a x * ψ x)
      (riemannianVolumeMeasure I M (g t)) ∧
    rateLoad g₀ hg hKD hb ψ hψ hψc t a =
      -(∫ x, metricScalarAt (g t) x * scalarH1ToL2 g₀ a x * ψ x
        ∂riemannianVolumeMeasure I M (g t)) := by
  have he (x : M) : volumeRate g t x = -metricScalarAt (g t) x := by
    unfold volumeRate
    rw [PDE.RicciFlow.traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g (hpde t t.property)]
    ring
  have hfun : (fun x => scalarH1ToL2 g₀ a x * (volumeRate g t x * ψ x)) =
      fun x => -(metricScalarAt (g t) x * scalarH1ToL2 g₀ a x * ψ x) := by
    funext x
    rw [he]
    ring
  have hh := scalarPair_physical g₀ (g t) (hb t t.property)
    (fun x => volumeRate g t x * ψ x) (rate_weight_memLp hg (hKD t.property) hψ hψc) a
  rw [hfun] at hh
  exact ⟨integrable_neg_iff.mp hh.1, hh.2.trans (integral_neg _)⟩


private lemma rateLoad_core_ftc (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi C : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular)
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hψc : HasCompactSupport ψ)
    (R : Icc lo hi → TensorH1Compl g₀ 0 0 →L[ℝ] ℝ)
    (hR : R = rateLoad g₀ hg hKD hb ψ hψ hψc)
    (hc : Continuous (fun p : Icc lo hi × TensorH1Compl g₀ 0 0 => R p.1 p.2))
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f)
    (s t : ℝ) (hs : s ∈ Icc lo hi) (ht : t ∈ Icc lo hi) :
    let a := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ f hf hfc⟩
    let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
    scalarMetricFamilyMass g₀ g hb ⟨t, ht⟩ a b -
      scalarMetricFamilyMass g₀ g hb ⟨s, hs⟩ a b =
      ∫ r in s..t, R (projIcc lo hi hlt.le r) a := by
  dsimp only
  let a := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ f hf hfc⟩
  have hr : Continuous (fun r => R (projIcc lo hi hlt.le r) a) :=
    hc.comp ((continuous_projIcc (h := hlt.le)).prodMk continuous_const)
  have hd (r : ℝ) (hr : r ∈ uIcc s t) :
      HasDerivAt (fun u => ∫ x, f x * ψ x ∂riemannianVolumeMeasure I M (g u))
        (R (projIcc lo hi hlt.le r) a) r := by
    have hk := uIcc_subset_Icc hs ht hr
    rw [projIcc_of_mem hlt.le hk, hR, rateLoad_core]
    convert (scalarCompactMass_hasDerivAt hg f ψ hf hψ hfc (hKD hk)).2 using 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by dsimp [volumeRate]; ring)
  rw [(scalarMetricFamilyForms_core g₀ g hb f ψ hf hψ hfc hψc ⟨t, ht⟩).2.2.1,
    (scalarMetricFamilyForms_core g₀ g hb f ψ hf hψ hfc hψc ⟨s, hs⟩).2.2.1]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hr.intervalIntegrable s t)).symm

private lemma rateLoad_ftc (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi C B : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular)
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hψc : HasCompactSupport ψ)
    (R : Icc lo hi → TensorH1Compl g₀ 0 0 →L[ℝ] ℝ)
    (hR : R = rateLoad g₀ hg hKD hb ψ hψ hψc)
    (hc : Continuous (fun p : Icc lo hi × TensorH1Compl g₀ 0 0 => R p.1 p.2))
    (hB : ∀ t a, |R t a| ≤ B * ‖a‖)
    (a : TensorH1Compl g₀ 0 0) (s t : ℝ) (hs : s ∈ Icc lo hi) (ht : t ∈ Icc lo hi) :
    let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
    scalarMetricFamilyMass g₀ g hb ⟨t, ht⟩ a b -
      scalarMetricFamilyMass g₀ g hb ⟨s, hs⟩ a b =
      ∫ r in s..t, R (projIcc lo hi hlt.le r) a := by
  let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
  let L := (scalarMetricFamilyMass g₀ g hb ⟨t, ht⟩).flip b -
    (scalarMetricFamilyMass g₀ g hb ⟨s, hs⟩).flip b
  let J := interval_linear (fun r => R (projIcc lo hi hlt.le r))
    (fun a => hc.comp ((continuous_projIcc (h := hlt.le)).prodMk continuous_const))
    (fun r a => hB _ a) s t
  have he : (L : TensorH1Compl g₀ 0 0 → ℝ) = J := by
    apply Continuous.ext_on (dense_scalar_lifts_tensorH1Compl g₀) L.continuous J.continuous
    rintro a ⟨f, hf, hfc, rfl⟩
    exact rateLoad_core_ftc g₀ hg hlt hKD hb ψ hψ hψc R hR hc f hf hfc s t hs ht
  exact congrFun he a


private abbrev compactTestConclusion
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (_hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (_hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (_hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hψc : HasCompactSupport ψ) : Prop :=
  let K := Icc lo hi
  let ν := volume.restrict K
  let H₁ := TensorH1Compl g₀ 0 0
  let Z := Lp H₁ 2 ν
  let b : H₁ := smoothToTensorH1Compl g₀ 0 0
    (⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩ : SmoothCcTensorH1 g₀ 0 0)
  let j := scalarH1ToL2 g₀
  let μ := fun t : K => riemannianVolumeMeasure I M (g t)
  let m := scalarMetricFamilyMass g₀ g hb
  let pTime := projIcc lo hi hlt.le
  ∃ (B : ℝ) (R : K → H₁ →L[ℝ] ℝ), 0 ≤ B ∧
    (∀ (t : K) (a : H₁),
      Integrable (fun x => (j a) x * ψ x) (μ t) ∧
      m t a b = ∫ x, (j a) x * ψ x ∂μ t ∧
      Integrable (fun x => metricScalarAt (g t) x * (j a) x * ψ x) (μ t) ∧
      R t a = -(∫ x, metricScalarAt (g t) x * (j a) x * ψ x ∂μ t) ∧
      |R t a| ≤ B * ‖a‖) ∧
    Continuous (fun p : K × H₁ => R p.1 p.2) ∧
    (∀ (a : H₁) (t : ℝ) (ht : t ∈ K),
      HasDerivWithinAt (fun r => m (pTime r) a b) (R ⟨t, ht⟩ a) K t) ∧
    (∀ (a : H₁) (s t : ℝ) (hs : s ∈ K) (ht : t ∈ K),
      IntervalIntegrable (fun r => R (pTime r) a) volume s t ∧
      m ⟨t, ht⟩ a b - m ⟨s, hs⟩ a b = ∫ r in s..t, R (pTime r) a) ∧
    (∀ (X : ℝ → H₁) (Xd : H₁) (t : ℝ) (ht : t ∈ K),
      HasDerivWithinAt X Xd K t →
      HasDerivWithinAt (fun r => m (pTime r) (X r) b)
        (m ⟨t, ht⟩ Xd b + R ⟨t, ht⟩ (X t)) K t) ∧
    (∀ η : Lp ℝ 2 ν,
      ∃ ℓ : Z →L[ℝ] ℝ,
        (∀ V : Z,
          Integrable (fun r => η r * R (pTime r) (V r)) ν ∧
          ℓ V = ∫ r, η r * R (pTime r) (V r) ∂ν ∧
          |ℓ V| ≤ B * ‖η‖ * ‖V‖) ∧
        (∀ (Y : ℕ → Z) (V : Z),
          (∀ q : Z →L[ℝ] ℝ, Tendsto (fun n => q (Y n)) atTop (𝓝 (q V))) →
          Tendsto (fun n => ∫ r, η r * R (pTime r) (Y n r) ∂ν) atTop
            (𝓝 (∫ r, η r * R (pTime r) (V r) ∂ν))))


/-- A fixed compact scalar test has an actual moving-volume curvature load on native H¹.
The geometry-first bound yields closed-slab derivatives, oriented FTC, moving-curve
product differentiation, and the physical Bochner weak-pairing limit. -/
theorem scalarMetricCompactTest
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hψc : HasCompactSupport ψ) :
    compactTestConclusion g₀ hg hlt hKD hb hpde ψ hψ hψc := by
  dsimp only [compactTestConclusion]
  let b : TensorH1Compl g₀ 0 0 := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
  obtain ⟨S, hS, hbound⟩ := rate_compact_bound hg hKD hψc
  let L : ℝ := Real.sqrt (C ^ Module.finrank ℝ E) * C + 1
  let B : ℝ := S * L ^ 2 * ‖b‖
  obtain ⟨R, hReq⟩ : ∃ R : Icc lo hi → TensorH1Compl g₀ 0 0 →L[ℝ] ℝ,
      R = rateLoad g₀ hg hKD hb ψ hψ hψc := ⟨_, rfl⟩
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hS (sq_nonneg L)) (norm_nonneg b)
  have hR : ∀ (t : Icc lo hi) (a : TensorH1Compl g₀ 0 0), |R t a| ≤ B * ‖a‖ :=
    fun t a => by
      rw [hReq]
      exact rate_load_bound g₀ hg hKD hb ψ hψ hψc hS hbound t a
  have hc : Continuous (fun p : Icc lo hi × TensorH1Compl g₀ 0 0 => R p.1 p.2) :=
    by
      rw [hReq]
      apply rateLoad_continuous g₀ hg hKD hb ψ hψ hψc (B := B)
      intro t a
      simpa only [← hReq] using hR t a
  have hrc (a : TensorH1Compl g₀ 0 0) :
      Continuous (fun r => R (projIcc lo hi hlt.le r) a) :=
    hc.comp ((continuous_projIcc (h := hlt.le)).prodMk continuous_const)
  have hftc := rateLoad_ftc g₀ hg hlt hKD hb ψ hψ hψc R hReq hc hR
  have hd (a : TensorH1Compl g₀ 0 0) (t : ℝ) (ht : t ∈ Icc lo hi) :
      HasDerivWithinAt (fun r => scalarMetricFamilyMass g₀ g hb
        (projIcc lo hi hlt.le r) a b) (R ⟨t, ht⟩ a) (Icc lo hi) t :=
    derivative_of_interval_identity hlt
      (fun t => (scalarMetricFamilyMass g₀ g hb t).flip b) R hc hftc a t ht
  refine ⟨B, R, hB, ?_, hc, hd, ?_, ?_, ?_⟩
  · intro t a
    have hm := mass_physical g₀ g hb ψ hψ hψc t a
    have hr := rateLoad_physical g₀ hg hKD hb hpde ψ hψ hψc t a
    exact ⟨hm.1, hm.2, hr.1, by simpa only [← hReq] using hr.2, hR t a⟩
  · intro a s t hs ht
    exact ⟨(hrc a).intervalIntegrable s t, hftc a s t hs ht⟩
  · intro X Xd t ht hX
    let Lm : ℝ → TensorH1Compl g₀ 0 0 →L[ℝ] ℝ :=
      fun r => (scalarMetricFamilyMass g₀ g hb (projIcc lo hi hlt.le r)).flip b
    have hm : Continuous (fun p : ℝ × TensorH1Compl g₀ 0 0 => Lm p.1 p.2) := by
      exact Continuous.comp
        (g := fun p : Icc lo hi × (TensorH1Compl g₀ 0 0 × TensorH1Compl g₀ 0 0) =>
          scalarMetricFamilyMass g₀ g hb p.1 p.2.1 p.2.2)
        (f := fun p : ℝ × TensorH1Compl g₀ 0 0 => (projIcc lo hi hlt.le p.1, (p.2, b)))
        (scalarMetricFamilyForms_continuous g₀ hg hKD hb).1
        (((continuous_projIcc (h := hlt.le)).comp continuous_fst).prodMk
          (continuous_snd.prodMk continuous_const))
    simpa only [Lm, ContinuousLinearMap.flip_apply, projIcc_of_mem hlt.le ht] using
      linear_curve_deriv Lm hm hX (hd (X t) t ht)
  · intro η
    have hcr : Continuous (fun p : ℝ × TensorH1Compl g₀ 0 0 =>
        R (projIcc lo hi hlt.le p.1) p.2) := hc.comp
      (((continuous_projIcc (h := hlt.le)).comp continuous_fst).prodMk continuous_snd)
    obtain ⟨ℓ, hℓ⟩ := exists_weighted_load (fun r => R (projIcc lo hi hlt.le r))
      hcr hB (fun r a => hR _ a) (volume.restrict (Icc lo hi)) η
    refine ⟨ℓ, hℓ, ?_⟩
    intro Y V hweak
    simp_rw [← (hℓ _).2.1]
    exact hweak ℓ

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
