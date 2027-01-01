/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarGalerkinCompactTrace
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# The physical mass as a weakly continuous scalar L² dual

Uniform finite Galerkin mass bounds extend the canonical compact-test
representatives on the same weak subsequence to the physical scalar L² dual.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private lemma continuous_bound {lo hi : ℝ} (hlt : lo < hi) {f : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hc : ContinuousOn f (Icc lo hi))
    (ha : ∀ᵐ t ∂volume.restrict (Icc lo hi), ‖f t‖ ≤ R) :
    ∀ t ∈ Icc lo hi, ‖f t‖ ≤ R := by
  have he : f =ᵐ[volume.restrict (Icc lo hi)] fun t => max (-R) (min (f t) R) := by
    filter_upwards [ha] with t ht
    rw [Real.norm_eq_abs, abs_le] at ht
    rw [min_eq_left ht.2, max_eq_right ht.1]
  have hh := Measure.eqOn_Icc_of_ae_eq volume hlt.ne he hc
    (by fun_prop)
  intro t ht
  rw [hh ht, Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private lemma extend_traces {S L : Type*} [AddCommGroup S] [Module ℝ S]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {lo hi : ℝ} (hlt : lo < hi) (e : S →ₗ[ℝ] L) (hd : DenseRange e)
    (M : ℝ → L →L[ℝ] ℝ) (f : S → ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hc : ∀ a, ContinuousOn (f a) (Icc lo hi))
    (ha : ∀ a, f a =ᵐ[volume.restrict (Icc lo hi)] fun r => M r (e a))
    (hb : ∀ a t, t ∈ Icc lo hi → ‖f a t‖ ≤ K * ‖e a‖) :
    ∃ ell : Icc lo hi → (L →L[ℝ] ℝ),
      (∀ t, ‖ell t‖ ≤ K) ∧
      (∀ b, Continuous (fun t => ell t b)) ∧
      (∀ b, (fun r => ell (projIcc lo hi hlt.le r) b) =ᵐ[volume.restrict (Icc lo hi)]
        fun r => M r b) ∧
      (∀ a t, ell t (e a) = f a t) := by
  classical
  let F : Icc lo hi → S →ₗ[ℝ] ℝ := fun t => {
    toFun := fun a => f a t
    map_add' := by
      intro a b
      apply Measure.eqOn_Icc_of_ae_eq volume hlt.ne _ (hc (a+b)) ((hc a).add (hc b)) t.property
      filter_upwards [ha (a+b), ha a, ha b] with r hr hr' hr''
      simp only [Pi.add_apply,hr,hr',hr'',map_add]
    map_smul' := by
      intro c a
      apply Measure.eqOn_Icc_of_ae_eq volume hlt.ne _ (hc (c • a))
        ((hc a).const_smul c) t.property
      filter_upwards [ha (c • a), ha a] with r hr hr'
      simp only [Pi.smul_apply,hr,hr',map_smul] }
  let ell := fun t : Icc lo hi => (F t).extendOfNorm e
  have he (a : S) (t : Icc lo hi) : ell t (e a) = f a t :=
    LinearMap.extendOfNorm_eq hd ⟨K,fun a => hb a t t.property⟩ a
  have hn (t : Icc lo hi) : ‖ell t‖ ≤ K :=
    LinearMap.opNorm_extendOfNorm_le hd hK (fun a => hb a t t.property)
  have hap (b : L) : ∃ x : ℕ → S, Tendsto (fun n => e (x n)) atTop (𝓝 b) := by
    obtain ⟨y,hy,ht⟩ := mem_closure_iff_seq_limit.mp (hd b)
    choose x hx using hy
    exact ⟨x, by simpa only [show (fun n => e (x n)) = y from funext hx] using ht⟩
  refine ⟨ell,hn,?_,?_,he⟩
  · intro b
    obtain ⟨x,hx⟩ := hap b
    have hu : TendstoUniformly (fun (n : ℕ) (t : Icc lo hi) => ell t (e (x n)))
        (fun t => ell t b) atTop := by
      apply Metric.tendstoUniformly_iff.mpr
      intro ε hε
      have ht : Tendsto (fun n => K * ‖e (x n) - b‖) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := K)).mul (hx.sub (tendsto_const_nhds (x := b))).norm
      filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn' t
      rw [dist_comm, dist_eq_norm, ← map_sub]
      exact ((ell t).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right (hn t) (norm_nonneg _))).trans_lt hn'
    exact hu.continuous (Eventually.of_forall fun n => by
      simp only [he]
      convert continuousOn_iff_continuous_domRestrict.mp (hc (x n)) using 1
      all_goals rfl).frequently
  · intro b
    obtain ⟨x,hx⟩ := hap b
    have hseq : ∀ᵐ r ∂volume.restrict (Icc lo hi), ∀ n, f (x n) r = M r (e (x n)) :=
      ae_all_iff.mpr (fun n => ha (x n))
    filter_upwards [hseq,ae_restrict_mem measurableSet_Icc] with r hr hrK
    have heq (n : ℕ) : ell (projIcc lo hi hlt.le r) (e (x n)) = M r (e (x n)) := by
      rw [he]
      simpa only [projIcc_of_mem hlt.le hrK] using hr n
    exact tendsto_nhds_unique ((ell (projIcc lo hi hlt.le r)).continuous.tendsto b |>.comp hx)
      (by simpa only [Function.comp_def,heq] using (M r).continuous.tendsto b |>.comp hx)

private lemma weak_pair_bound {H₁ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    {lo hi : ℝ} (Q : ℝ → H₁ →L[ℝ] H₁ →L[ℝ] ℝ)
    (X : ℕ → ℝ → H₁) (V : ℝ → H₁) (σ : ℕ → ℕ)
    (hp : ∀ B : Lp H₁ 2 (volume.restrict (Icc lo hi)),
      Integrable (fun r => Q r (V r) (B r)) (volume.restrict (Icc lo hi)) ∧
      (∀ n, Integrable (fun r => Q r (X n r) (B r)) (volume.restrict (Icc lo hi))) ∧
      Tendsto (fun n => ∫ r, Q r (X (σ n) r) (B r) ∂volume.restrict (Icc lo hi)) atTop
        (𝓝 (∫ r, Q r (V r) (B r) ∂volume.restrict (Icc lo hi))))
    (b : H₁) (R : ℝ)
    (hb : ∀ n r, r ∈ Icc lo hi → ‖Q r (X n r) b‖ ≤ R) :
    ∀ᵐ r ∂volume.restrict (Icc lo hi), ‖Q r (V r) b‖ ≤ R := by
  classical
  let ν := volume.restrict (Icc lo hi)
  have hset (s : Set ℝ) (hs : MeasurableSet s) :
      Integrable (s.indicator (fun r => Q r (V r) b)) ν ∧
      (∀ n, Integrable (s.indicator (fun r => Q r (X n r) b)) ν) ∧
      Tendsto (fun n => ∫ r in s, Q r (X (σ n) r) b ∂ν) atTop
        (𝓝 (∫ r in s, Q r (V r) b ∂ν)) := by
    let B : Lp H₁ 2 ν := indicatorConstLp 2 hs (measure_ne_top ν s) b
    have he (Y : ℝ → H₁) : (fun r => Q r (Y r) (B r)) =ᵐ[ν]
        s.indicator (fun r => Q r (Y r) b) := by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs)
        (hμs := measure_ne_top ν s) (c := b)] with r hr
      change B r = s.indicator (fun _ => b) r at hr
      rw [hr]
      by_cases h : r ∈ s
      · simp only [indicator_of_mem h]
      · simp only [indicator_of_notMem h,map_zero]
    obtain ⟨hV,hX,ht⟩ := hp B
    have hi (Y : ℝ → H₁) : (∫ r, Q r (Y r) (B r) ∂ν) = ∫ r in s, Q r (Y r) b ∂ν :=
      (integral_congr_ae (he Y)).trans (integral_indicator hs)
    refine ⟨hV.congr (he V),fun n => (hX n).congr (he (X n)),?_⟩
    change Tendsto (fun n => ∫ r, Q r (X (σ n) r) (B r) ∂ν) atTop
      (𝓝 (∫ r, Q r (V r) (B r) ∂ν)) at ht
    simpa only [hi] using ht
  have hV : Integrable (fun r => Q r (V r) b) ν := by
    simpa only [indicator_univ] using (hset univ MeasurableSet.univ).1
  have hupper : (fun r => Q r (V r) b) ≤ᵐ[ν] (fun _ => R) := by
    apply ae_le_of_forall_setIntegral_le hV (integrable_const R)
    intro s hs _hfin
    apply le_of_tendsto (hset s hs).2.2
    apply Eventually.of_forall
    intro n
    apply integral_mono_ae ((integrable_indicator_iff hs).mp ((hset s hs).2.1 (σ n)))
      (integrable_const R)
    filter_upwards [ae_mono (Measure.restrict_le_self)
      (ae_restrict_mem measurableSet_Icc)] with r hr
    exact le_trans (le_abs_self _) (by simpa only [Real.norm_eq_abs] using hb (σ n) r hr)
  have hlower : (fun _ => -R) ≤ᵐ[ν] (fun r => Q r (V r) b) := by
    apply ae_le_of_forall_setIntegral_le (integrable_const (-R)) hV
    intro s hs _hfin
    apply ge_of_tendsto (hset s hs).2.2
    apply Eventually.of_forall
    intro n
    apply integral_mono_ae (integrable_const (-R))
      ((integrable_indicator_iff hs).mp ((hset s hs).2.1 (σ n)))
    filter_upwards [ae_mono (Measure.restrict_le_self)
      (ae_restrict_mem measurableSet_Icc)] with r hr
    have h := hb (σ n) r hr
    rw [Real.norm_eq_abs,abs_le] at h
    exact h.1
  filter_upwards [hupper,hlower] with r hu hl
  exact (abs_le.mpr ⟨hl,hu⟩ : |Q r (V r) b| ≤ R)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- Native Borel measurable structure. -/
private local instance : MeasurableSpace M := borel M
/-- Compatibility with the native topology. -/
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
private lemma volume_bound (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C) :
    riemannianVolumeMeasure I M r ≤ ENNReal.ofReal (Real.sqrt (C ^ Module.finrank ℝ E)) •
      riemannianVolumeMeasure I M q :=
  volumeMeasure_le q r (lt_of_lt_of_le zero_lt_one hb.1)
    (fun x v => (hb.2 x (mem_univ x) v).2)

omit [I.Boundaryless] in
private lemma moving_memLp (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C) {f : M → ℝ}
    (hf : MemLp f 2 (riemannianVolumeMeasure I M q)) :
    MemLp f 2 (riemannianVolumeMeasure I M r) :=
  hf.of_measure_le_smul ENNReal.ofReal_ne_top (volume_bound q r hb)

omit [I.Boundaryless] in
private lemma moving_pair_bound (q r : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q r C)
    (f h : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
    Integrable (fun x => f x * h x) (riemannianVolumeMeasure I M r) ∧
    |∫ x, f x * h x ∂riemannianVolumeMeasure I M r| ≤
      ((Real.sqrt (C ^ Module.finrank ℝ E)) ^ (1/2 : ℝ))^2 * ‖f‖ * ‖h‖ := by
  let L : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M r) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (volume_bound q r hb)
  have he : (∫ x, f x * h x ∂riemannianVolumeMeasure I M r) = ⟪L f,L h⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (volume_bound q r hb) f,
      Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (volume_bound q r hb) h] with x hf hh
    simp only [Real.inner_apply, L, hf, hh]
  have hN (u : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
      ‖L u‖ ≤ (Real.sqrt (C ^ Module.finrank ℝ E)) ^ (1/2 : ℝ) * ‖u‖ := by
    apply (L.le_opNorm u).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg u)
    simpa [L] using Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2)
      ENNReal.ofReal_ne_top (volume_bound q r hb)
  refine ⟨(moving_memLp q r hb (Lp.memLp f)).integrable_mul
    (moving_memLp q r hb (Lp.memLp h)), ?_⟩
  rw [he]
  calc
    _ ≤ ‖L f‖ * ‖L h‖ := abs_real_inner_le_norm _ _
    _ ≤ ((Real.sqrt (C ^ Module.finrank ℝ E)) ^ (1/2 : ℝ) * ‖f‖) *
        ((Real.sqrt (C ^ Module.finrank ℝ E)) ^ (1/2 : ℝ) * ‖h‖) := by gcongr; exacts [hN f,hN h]
    _ = _ := by ring

omit [I.Boundaryless] in
private def compactLp (g₀ : SmoothRiemannianMetric I M) :
    compactlySupportedSmoothFunctions I M →ₗ[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g₀) where
  toFun ψ := (compactlySupportedSmoothFunctions_memLp g₀ ψ.2 (p := 2)).toLp (ψ.1 : M → ℝ)
  map_add' ψ φ := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (compactlySupportedSmoothFunctions_memLp g₀ (ψ+φ).2 (p := 2)),
      Lp.coeFn_add ((compactlySupportedSmoothFunctions_memLp g₀ ψ.2 (p := 2)).toLp _)
        ((compactlySupportedSmoothFunctions_memLp g₀ φ.2 (p := 2)).toLp _),
      MemLp.coeFn_toLp (compactlySupportedSmoothFunctions_memLp g₀ ψ.2 (p := 2)),
      MemLp.coeFn_toLp (compactlySupportedSmoothFunctions_memLp g₀ φ.2 (p := 2))] with x h h' hψ hφ
    simp only [h,h',Pi.add_apply,hψ,hφ]
    rfl
  map_smul' c ψ := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp
      (compactlySupportedSmoothFunctions_memLp g₀ (c • ψ).2 (p := 2)),
      Lp.coeFn_smul c ((compactlySupportedSmoothFunctions_memLp g₀ ψ.2 (p := 2)).toLp _),
      MemLp.coeFn_toLp (compactlySupportedSmoothFunctions_memLp g₀ ψ.2 (p := 2))] with x h h' hψ
    simp only [RingHom.id_apply,h,h',Pi.smul_apply,hψ]
    rfl

omit [I.Boundaryless] in
private lemma compactLp_dense (g₀ : SmoothRiemannianMetric I M) : DenseRange (compactLp g₀) :=
  compactlySupportedSmoothFunctions_dense_image_in_Lp (p := 2) g₀ (by norm_num)

private lemma compactLp_core (g₀ : SmoothRiemannianMetric I M)
    (ψ : compactlySupportedSmoothFunctions I M) :
    scalarH1ToL2 g₀ (smoothToTensorH1Compl g₀ 0 0
      ⟨SmoothCcTensor.ofScalar g₀ ψ.1 ψ.1.contMDiff ψ.2⟩) = compactLp g₀ ψ := by
  rw [scalarH1ToL2_smoothToTensorH1Compl]
  apply Lp.ext
  filter_upwards [(SmoothCcTensor.memLp_scalar0 g₀
      (SmoothCcTensor.ofScalar g₀ ψ.1 ψ.1.contMDiff ψ.2) 2).coeFn_toLp,
    (compactlySupportedSmoothFunctions_memLp g₀ ψ.2 (p := 2)).coeFn_toLp] with x hx hx'
  exact hx.trans ((congrFun (SmoothCcTensor.scalar0_ofScalar g₀
    (ψ.1 : M → ℝ) ψ.1.contMDiff (show HasCompactSupport (ψ.1 : M → ℝ) from ψ.2)) x).trans hx'.symm)

private lemma mass_l2_eq (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (t : K) (a b : TensorH1Compl g₀ 0 0) :
    scalarMetricFamilyMass g₀ g hb t a b =
      scalarL2MetricFamilyMass g₀ g hb t (scalarH1ToL2 g₀ a) (scalarH1ToL2 g₀ b) := by
  rw [(scalarL2MetricFamilyMass_pair g₀ g hb t _ _).2]
  change ⟪scalarH1ToL2 (g t) (scalarH1MetricEquiv g₀ (g t) (hb t t.property) a),
    scalarH1ToL2 (g t) (scalarH1MetricEquiv g₀ (g t) (hb t t.property) b)⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(scalarH1MetricEquiv_ae g₀ (g t) (hb t t.property) a).2,
    (scalarH1MetricEquiv_ae g₀ (g t) (hb t t.property) b).2] with x ha hb'
  simp only [Real.inner_apply,ha,hb']

omit [I.Boundaryless] in
private lemma mass_bound (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (t : K) (a b : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) :
    ‖scalarL2MetricFamilyMass g₀ g hb t a b‖ ≤
      ((Real.sqrt (C ^ Module.finrank ℝ E)) ^ (1/2 : ℝ))^2 * ‖a‖ * ‖b‖ := by
  rw [Real.norm_eq_abs,(scalarL2MetricFamilyMass_pair g₀ g hb t a b).2]
  exact (moving_pair_bound g₀ (g t) (hb t t.property) a b).2

omit [I.Boundaryless] in
private lemma mass_core_pair (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (t : K) (a : Lp ℝ 2 (riemannianVolumeMeasure I M g₀))
    (ψ : compactlySupportedSmoothFunctions I M) :
    scalarL2MetricFamilyMass g₀ g hb t a (compactLp g₀ ψ) =
      ∫ x, a x * ψ.1 x ∂riemannianVolumeMeasure I M (g t) := by
  rw [(scalarL2MetricFamilyMass_pair g₀ g hb t a _).2]
  apply integral_congr_ae
  have hac := Measure.absolutelyContinuous_of_le_smul (volume_bound g₀ (g t) (hb t t.property))
  filter_upwards [hac.ae_eq (compactlySupportedSmoothFunctions_memLp g₀ ψ.2 (p := 2)).coeFn_toLp]
    with x hx
  exact congrArg (fun z => a x * z) hx

private lemma mass_time_integrable (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi C : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular)
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (V : Lp (TensorH1Compl g₀ 0 0) 2 (volume.restrict (Icc lo hi)))
    (b : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) :
    Integrable (fun r => scalarL2MetricFamilyMass g₀ g hb (projIcc lo hi hlt.le r)
      (scalarH1ToL2 g₀ (V r)) b) (volume.restrict (Icc lo hi)) := by
  let d := ((Real.sqrt (C ^ Module.finrank ℝ E)) ^ (1/2 : ℝ))^2
  have hm := (scalarL2MetricFamilyMass_continuous g₀ g hb hg hKD).comp_aestronglyMeasurable
    ((continuous_projIcc (a := lo) (b := hi) (h := hlt.le)).aestronglyMeasurable.prodMk
      (((scalarH1ToL2 g₀).continuous.comp_aestronglyMeasurable
        (Lp.memLp V).aestronglyMeasurable).prodMk
        (aestronglyMeasurable_const (b := b))))
  have hnorm : Integrable (fun r => ‖V r‖) (volume.restrict (Icc lo hi)) :=
    ((Lp.memLp V).integrable (by norm_num)).norm
  apply ((hnorm.const_mul d).mul_const ‖b‖).mono' hm
  apply ae_of_all
  intro r
  exact (mass_bound g₀ g hb _ _ b).trans (by
    gcongr
    exact norm_scalarH1ToL2_apply_le g₀ (V r))

private lemma physical_dual (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi C : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular)
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (X : ℕ → ℝ → TensorH1Compl g₀ 0 0)
    (V : Lp (TensorH1Compl g₀ 0 0) 2 (volume.restrict (Icc lo hi))) (σ : ℕ → ℕ)
    (hp : ∀ B : Lp (TensorH1Compl g₀ 0 0) 2 (volume.restrict (Icc lo hi)),
      Integrable (fun r => scalarMetricFamilyMass g₀ g hb (projIcc lo hi hlt.le r)
        (V r) (B r)) (volume.restrict (Icc lo hi)) ∧
      (∀ n, Integrable (fun r => scalarMetricFamilyMass g₀ g hb (projIcc lo hi hlt.le r)
        (X n r) (B r)) (volume.restrict (Icc lo hi))) ∧
      Tendsto (fun n => ∫ r, scalarMetricFamilyMass g₀ g hb (projIcc lo hi hlt.le r)
        (X (σ n) r) (B r) ∂volume.restrict (Icc lo hi)) atTop
        (𝓝 (∫ r, scalarMetricFamilyMass g₀ g hb (projIcc lo hi hlt.le r)
          (V r) (B r) ∂volume.restrict (Icc lo hi))))
    (R : ℝ) (hR : 0 ≤ R)
    (hX : ∀ n t, t ∈ Icc lo hi → ‖scalarH1ToL2 g₀ (X n t)‖ ≤ R)
    (f₀ : Lp ℝ 2 (riemannianVolumeMeasure I M g₀))
    (f : compactlySupportedSmoothFunctions I M → ℝ → ℝ)
    (hc : ∀ ψ, ContinuousOn (f ψ) (Icc lo hi))
    (ha : ∀ ψ, f ψ =ᵐ[volume.restrict (Icc lo hi)] fun r =>
      ∫ x, scalarH1ToL2 g₀ (V r) x * ψ.1 x
        ∂riemannianVolumeMeasure I M (g (projIcc lo hi hlt.le r)))
    (hi₀ : ∀ ψ, f ψ lo = ∫ x, f₀ x * ψ.1 x ∂riemannianVolumeMeasure I M (g lo)) :
    let d := ((Real.sqrt (C ^ Module.finrank ℝ E)) ^ (1/2 : ℝ))^2
    ∃ ell : Icc lo hi → (Lp ℝ 2 (riemannianVolumeMeasure I M g₀) →L[ℝ] ℝ),
      (∀ t, ‖ell t‖ ≤ d * R) ∧
      (∀ b, Continuous (fun t => ell t b)) ∧
      (∀ b,
        (∀ r, Integrable (fun x => scalarH1ToL2 g₀ (V r) x * b x)
          (riemannianVolumeMeasure I M (g (projIcc lo hi hlt.le r)))) ∧
        Integrable (fun r => ∫ x, scalarH1ToL2 g₀ (V r) x * b x
          ∂riemannianVolumeMeasure I M (g (projIcc lo hi hlt.le r)))
          (volume.restrict (Icc lo hi)) ∧
        (fun r => ell (projIcc lo hi hlt.le r) b) =ᵐ[volume.restrict (Icc lo hi)]
          (fun r => ∫ x, scalarH1ToL2 g₀ (V r) x * b x
            ∂riemannianVolumeMeasure I M (g (projIcc lo hi hlt.le r))) ∧
        Integrable (fun x => f₀ x * b x) (riemannianVolumeMeasure I M (g lo)) ∧
        ell ⟨lo,le_rfl,hlt.le⟩ b = ∫ x, f₀ x * b x ∂riemannianVolumeMeasure I M (g lo)) ∧
      ∀ ψ t, ell t (compactLp g₀ ψ) = f ψ t := by
  intro d
  let pt := projIcc lo hi hlt.le
  let Q := fun r => scalarMetricFamilyMass g₀ g hb (pt r)
  let Mdual := fun r => scalarL2MetricFamilyMass g₀ g hb (pt r) (scalarH1ToL2 g₀ (V r))
  have hae (ψ : compactlySupportedSmoothFunctions I M) :
      f ψ =ᵐ[volume.restrict (Icc lo hi)] fun r => Mdual r (compactLp g₀ ψ) := by
    simpa only [Mdual,mass_core_pair] using ha ψ
  have hbound (ψ : compactlySupportedSmoothFunctions I M) (t : ℝ) (ht : t ∈ Icc lo hi) :
      ‖f ψ t‖ ≤ d * R * ‖compactLp g₀ ψ‖ := by
    let a := smoothToTensorH1Compl g₀ 0 0
      (⟨SmoothCcTensor.ofScalar g₀ ψ.1 ψ.1.contMDiff ψ.2⟩ : SmoothCcTensorH1 g₀ 0 0)
    have hfinite (n : ℕ) (r : ℝ) (hr : r ∈ Icc lo hi) :
        ‖Q r (X n r) a‖ ≤ d * R * ‖compactLp g₀ ψ‖ := by
      dsimp only [Q]
      rw [mass_l2_eq,compactLp_core]
      exact (mass_bound g₀ g hb _ _ _).trans (by
        gcongr
        exact hX n r hr)
    have hw := weak_pair_bound Q X V σ hp a (d * R * ‖compactLp g₀ ψ‖) hfinite
    have he : f ψ =ᵐ[volume.restrict (Icc lo hi)] fun r => Q r (V r) a := by
      simpa only [Q,a,Mdual,mass_l2_eq,compactLp_core] using hae ψ
    apply continuous_bound hlt (mul_nonneg (mul_nonneg (sq_nonneg _) hR) (norm_nonneg _))
      (hc ψ) _ t ht
    filter_upwards [he,hw] with r hr hwr
    rw [hr]
    exact hwr
  obtain ⟨ell,hn,hcont,heq,hcore⟩ := extend_traces hlt (compactLp g₀) (compactLp_dense g₀)
    Mdual f (d * R) (mul_nonneg (sq_nonneg _) hR) hc hae hbound
  have hinit : ell ⟨lo,le_rfl,hlt.le⟩ = scalarL2MetricFamilyMass g₀ g hb ⟨lo,le_rfl,hlt.le⟩ f₀ := by
    apply DFunLike.coe_injective
    apply (compactLp_dense g₀).equalizer (ell ⟨lo,le_rfl,hlt.le⟩).continuous
      (scalarL2MetricFamilyMass g₀ g hb ⟨lo,le_rfl,hlt.le⟩ f₀).continuous
    funext ψ
    exact (hcore ψ ⟨lo,le_rfl,hlt.le⟩).trans
      ((hi₀ ψ).trans (mass_core_pair g₀ g hb ⟨lo,le_rfl,hlt.le⟩ f₀ ψ).symm)
  refine ⟨ell,hn,hcont,?_,hcore⟩
  intro b
  have hpair (r : ℝ) := scalarL2MetricFamilyMass_pair g₀ g hb (pt r) (scalarH1ToL2 g₀ (V r)) b
  have hzero := scalarL2MetricFamilyMass_pair g₀ g hb ⟨lo,le_rfl,hlt.le⟩ f₀ b
  refine ⟨fun r => (hpair r).1,?_,?_,hzero.1,?_⟩
  · exact (mass_time_integrable g₀ hg hlt hKD hb V b).congr
      (ae_of_all _ (fun r => (hpair r).2))
  · exact (heq b).trans (ae_of_all _ (fun r => (hpair r).2))
  · rw [hinit]
    exact hzero.2

private abbrev massDualConclusion
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (_hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (κ : ℝ) (_hκ : 0 ≤ κ)
    (_hR : ∀ t ∈ Icc lo hi, ∀ x : M, -κ ≤ metricScalarAt (g t) x) : Prop :=
  let μ₀ := riemannianVolumeMeasure I M g₀
  let ν := volume.restrict (Icc lo hi)
  let H₁ := TensorH1Compl g₀ 0 0
  let Z := Lp H₁ 2 ν
  let s : Icc lo hi := ⟨lo, le_rfl, hlt.le⟩
  let pTime := projIcc lo hi hlt.le
  let μ := fun r : ℝ => riemannianVolumeMeasure I M (g (pTime r))
  let T := fun t : Icc lo hi => scalarH1MetricEquiv g₀ (g t) (hb t t.property)
  let m := scalarMetricFamilyMass g₀ g hb
  let e := scalarMetricFamilyEnergy g₀ g hb
  ∃ A : ℝ, 1 ≤ A ∧
    ∃ (v : ℕ → M → ℝ) (hv : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (v i))
      (hc : ∀ i, HasCompactSupport (v i)),
      let a := fun i => smoothToTensorH1Compl g₀ 0 0
        (⟨SmoothCcTensor.ofScalar g₀ (v i) (hv i) (hc i)⟩ : SmoothCcTensorH1 g₀ 0 0)
      let W := fun n => scalarH1CountableSpan g₀ v hv hc n
      DenseRange a ∧ DenseRange (fun i => scalarH1ToL2 g₀ (a i)) ∧
      (∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
        ∃ (L : Set M) (τ : ℕ → ℕ), IsCompact L ∧ tsupport ψ ⊆ L ∧
          (∀ k, tsupport (v (τ k)) ⊆ L) ∧
          Tendsto (fun k => a (τ k)) atTop
            (𝓝 (smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩))) ∧
      ∃ (φ : ∀ n, Fin (Module.finrank ℝ (W n)) → M → ℝ)
        (hφ : ∀ n i, ContMDiff I 𝓘(ℝ) ∞ (φ n i))
        (hφc : ∀ n i, HasCompactSupport (φ n i))
        (hJ : ∀ n, Injective (scalarCompactTrialMap g₀ (φ n) (hφ n) (hφc n))),
        let J := fun n => scalarCompactTrialMap g₀ (φ n) (hφ n) (hφc n)
        (∀ n, J n = (W n).subtypeL) ∧
        (∀ n, LinearMap.range (J n).toLinearMap = W n) ∧
        (∀ n i, tsupport (φ n i) ⊆ ⋃ j : Fin n, tsupport (v j)) ∧
        (∀ n (w : W n), tsupport (scalarCompactTrialFunction (φ n) w) ⊆
          ⋃ j : Fin n, tsupport (v j)) ∧
        (∀ i, ∀ᶠ n in atTop, ∃ w : W n, J n w = a i) ∧
        (∀ m n (hmn : m ≤ n) (w : W m),
          scalarCompactTrialFunction (φ n)
            (Submodule.inclusion (scalarH1CountableSpan_mono g₀ v hv hc hmn) w) =
          scalarCompactTrialFunction (φ m) w) ∧
        ∀ (f₀ : Lp ℝ 2 μ₀) (F : Lp (Lp ℝ 2 μ₀) 2 ν),
        let u₀ := fun n => scalarFiniteL2SourceCoefficient g₀ g hb
          (φ n) (hφ n) (hφc n) (hJ n) s f₀
        let U := fun n => scalarFiniteL2ForcedEvolution g₀ hg hlt hKD hb
          (φ n) (hφ n) (hφc n) (hJ n) F s (u₀ n)
        let X := fun n r => J n (U n r)
        let data := ‖f₀‖^2 + ‖F‖^2
        ∃ hX : ∀ n, MemLp (X n) 2 ν,
          let Y : ℕ → Z := fun n => (hX n).toLp (X n)
          ∃ (V : Z) (σ : ℕ → ℕ), StrictMono σ ∧
            (∀ ℓ : Z →L[ℝ] ℝ,
              Tendsto (fun n => ℓ (Y (σ n))) atTop (𝓝 (ℓ V))) ∧
            ‖V‖^2 ≤ Filter.liminf (fun n => ‖Y n‖^2) atTop ∧
            Filter.liminf (fun n => ‖Y n‖^2) atTop ≤ A * data ∧
            (∀ B : Z,
              Integrable (fun r => m (pTime r) (V r) (B r)) ν ∧
              Integrable (fun r => e (pTime r) (V r) (B r)) ν ∧
              (∀ n, Integrable (fun r => m (pTime r) (X n r) (B r)) ν ∧
                Integrable (fun r => e (pTime r) (X n r) (B r)) ν) ∧
              Tendsto (fun n => ∫ r, m (pTime r) (X (σ n) r) (B r) ∂ν) atTop
                (𝓝 (∫ r, m (pTime r) (V r) (B r) ∂ν)) ∧
              Tendsto (fun n => ∫ r, e (pTime r) (X (σ n) r) (B r) ∂ν) atTop
                (𝓝 (∫ r, e (pTime r) (V r) (B r) ∂ν))) ∧
            ∃ ℓ : Icc lo hi → (Lp ℝ 2 μ₀ →L[ℝ] ℝ),
              (∀ t : Icc lo hi, ‖ℓ t‖^2 ≤ A * data) ∧
              (∀ b : Lp ℝ 2 μ₀, Continuous (fun t : Icc lo hi => ℓ t b)) ∧
              (∀ b : Lp ℝ 2 μ₀,
                (∀ r : ℝ, Integrable (fun x => scalarH1ToL2 g₀ (V r) x * b x) (μ r)) ∧
                Integrable (fun r => ∫ x, scalarH1ToL2 g₀ (V r) x * b x ∂μ r) ν ∧
                (fun r => ℓ (pTime r) b) =ᵐ[ν]
                  (fun r => ∫ x, scalarH1ToL2 g₀ (V r) x * b x ∂μ r) ∧
                Integrable (fun x => f₀ x * b x) (riemannianVolumeMeasure I M (g lo)) ∧
                ℓ s b = ∫ x, f₀ x * b x ∂riemannianVolumeMeasure I M (g lo)) ∧
            ∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
              let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
              let Mlim := fun r => ∫ x, scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
              let Elim := fun r => ∫ x, (g (pTime r)).inner x
                (scalarGlobalGradient (g (pTime r)) (T (pTime r) (V r)) x)
                (gradFun (g (pTime r)) ψ x) ∂μ r
              let Rlim := fun r => ∫ x, metricScalarAt (g (pTime r)) x *
                scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
              let L := fun r => ∫ x, F r x * ψ x ∂μ r
              (∀ r : ℝ,
                Integrable (fun x => scalarH1ToL2 g₀ (V r) x * ψ x) (μ r) ∧
                Integrable (fun x => (g (pTime r)).inner x
                  (scalarGlobalGradient (g (pTime r)) (T (pTime r) (V r)) x)
                  (gradFun (g (pTime r)) ψ x)) (μ r) ∧
                Integrable (fun x => metricScalarAt (g (pTime r)) x *
                  scalarH1ToL2 g₀ (V r) x * ψ x) (μ r) ∧
                Integrable (fun x => F r x * ψ x) (μ r) ∧
                m (pTime r) (V r) b = Mlim r ∧ e (pTime r) (V r) b = Elim r) ∧
              Integrable (fun x => f₀ x * ψ x) (riemannianVolumeMeasure I M (g lo)) ∧
              Integrable Mlim ν ∧ Integrable Elim ν ∧ Integrable Rlim ν ∧ Integrable L ν ∧
              (∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η hi = 0 →
                Integrable (fun r => deriv η r * Mlim r + η r * (L r - Elim r - Rlim r)) ν ∧
                (∫ r, deriv η r * Mlim r + η r * (L r - Elim r - Rlim r) ∂ν) =
                  -η lo * ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo)) ∧
              let I₀ := ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo)
              let rhs := fun r => L r - Elim r - Rlim r
              let mhat := fun t => I₀ + ∫ r in lo..t, rhs r
              Integrable rhs ν ∧
              AbsolutelyContinuousOnInterval mhat lo hi ∧
              ContinuousOn mhat (Icc lo hi) ∧
              Mlim =ᵐ[ν] mhat ∧
              mhat lo = I₀ ∧
              (∀ᵐ r ∂ν, HasDerivAt mhat (rhs r) r) ∧
              (∀ s ∈ Icc lo hi, ∀ t ∈ Icc lo hi,
                mhat t - mhat s = ∫ r in s..t, rhs r) ∧
              Tendsto mhat (𝓝[Icc lo hi] lo) (𝓝 I₀) ∧
              (∀ t ∈ Icc lo hi, Tendsto mhat (𝓝[Icc lo hi] t) (𝓝 (mhat t))) ∧
              (∀ z : ℝ → ℝ, ContinuousOn z (Icc lo hi) → z =ᵐ[ν] Mlim →
                EqOn z mhat (Icc lo hi)) ∧
              (∀ t : Icc lo hi, ℓ t (scalarH1ToL2 g₀ b) = mhat t) ∧
              ∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
                Integrable (fun r => deriv η r * Mlim r + η r * rhs r) ν ∧
                (∫ r, deriv η r * Mlim r + η r * rhs r ∂ν) =
                  η hi * mhat hi - η lo * I₀


/-- Uniform finite physical mass bounds produce one weakly continuous native L² dual
with the canonical compact-test traces and the original physical initial datum. -/
theorem scalarGalerkinMassDual
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hR : ∀ t ∈ Icc lo hi, ∀ x : M, -κ ≤ metricScalarAt (g t) x) :
    massDualConclusion g₀ hg hlt hKD hb hpde κ hκ hR := by
  classical
  unfold massDualConclusion
  intro μ₀ ν H₁ Z s pt μ T m e
  obtain ⟨A₀,hA₀,v,hv,hc,hd,hdL,happ,φ,hφ,hφc,hJi,hJ,hJr,hφsup,hwsup,had,hcoh,hall⟩ :=
    scalarGalerkinCompactTrace g₀ hg hlt hKD hb hpde κ hκ hR
  obtain ⟨B,hB,henergy⟩ := scalarGalerkinUniformEnergy g₀ hg hlt hKD hb hpde κ hκ hR
  let d := ((Real.sqrt (C ^ Module.finrank ℝ E)) ^ (1/2 : ℝ))^2
  let A := max A₀ (d^2 * B)
  refine ⟨A,hA₀.trans (le_max_left _ _),v,hv,hc,?_⟩
  intro a W
  refine ⟨hd,hdL,happ,φ,hφ,hφc,hJi,?_⟩
  intro J
  refine ⟨hJ,hJr,hφsup,hwsup,had,hcoh,?_⟩
  intro f₀ F u₀ U X data
  obtain ⟨hX,V,σ,hσ,hweak,hlo,hhi,hpairs,htests⟩ := hall f₀ F
  have hdata : 0 ≤ data := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hBd : 0 ≤ B * data := mul_nonneg (zero_le_one.trans hB) hdata
  have hfinite (n : ℕ) (t : ℝ) (ht : t ∈ Icc lo hi) :
      ‖scalarH1ToL2 g₀ (X n t)‖ ≤ Real.sqrt (B * data) := by
    have h := ((henergy (W n) (φ n) (hφ n) (hφc n) (hJi n) f₀ F).2.2.1 t ht).2.2
    have hs := Real.sq_sqrt hBd
    have hp := Real.sqrt_nonneg (B * data)
    nlinarith [norm_nonneg (scalarH1ToL2 g₀ (X n t))]
  have hex : ∀ ψ : compactlySupportedSmoothFunctions I M, ∃ f : ℝ → ℝ,
      ContinuousOn f (Icc lo hi) ∧
      f =ᵐ[ν] (fun r => ∫ x, scalarH1ToL2 g₀ (V r) x * ψ.1 x ∂μ r) ∧
      f lo = ∫ x, f₀ x * ψ.1 x ∂riemannianVolumeMeasure I M (g lo) := by
    intro ψ
    obtain ⟨hsp,hinit,hM,hE,hRint,hL,hw,hrhs,hac,hcont,heq,hzero,hrest⟩ :=
      htests ψ.1 ψ.1.contMDiff ψ.2
    exact ⟨_,hcont,heq.symm,hzero⟩
  choose fc hfc hfa hfi using hex
  have hp : ∀ B' : Z,
      Integrable (fun r => m (pt r) (V r) (B' r)) ν ∧
      (∀ n, Integrable (fun r => m (pt r) (X n r) (B' r)) ν) ∧
      Tendsto (fun n => ∫ r, m (pt r) (X (σ n) r) (B' r) ∂ν) atTop
        (𝓝 (∫ r, m (pt r) (V r) (B' r) ∂ν)) := by
    intro B'
    have h := hpairs B'
    exact ⟨h.1,fun n => (h.2.2.1 n).1,h.2.2.2.1⟩
  obtain ⟨ell,hn,hcont,heval,hcore⟩ := physical_dual g₀ hg hlt hKD hb X V σ hp
    (Real.sqrt (B * data)) (Real.sqrt_nonneg _) hfinite f₀ fc hfc hfa hfi
  refine ⟨hX,?_⟩
  intro Y
  refine ⟨V,σ,hσ,hweak,hlo,
    hhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hdata),
    hpairs,ell,?_,hcont,heval,?_⟩
  · intro t
    calc
      ‖ell t‖^2 ≤ (d * Real.sqrt (B * data))^2 :=
        (sq_le_sq₀ (norm_nonneg _)
          (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))).mpr (hn t)
      _ = d^2 * B * data := by rw [mul_pow,Real.sq_sqrt hBd]; ring
      _ ≤ A * data := mul_le_mul_of_nonneg_right (le_max_right _ _) hdata
  · intro ψ hψ hψc b Mlim Elim Rlim Lload
    obtain ⟨hsp,hinit,hM,hE,hRint,hL,hw,hrhs,hac,hct,heq,hzero,
      hder,hinc,hlo',hwithin,hunique,hbal⟩ :=
      htests ψ hψ hψc
    refine ⟨hsp,hinit,hM,hE,hRint,hL,hw,?_⟩
    intro I₀ rhs mhat
    refine ⟨hrhs,hac,hct,heq,hzero,hder,hinc,hlo',hwithin,hunique,?_,hbal⟩
    intro t
    let ψc : compactlySupportedSmoothFunctions I M := ⟨⟨ψ,hψ⟩,hψc⟩
    have hscalar : scalarH1ToL2 g₀ b = compactLp g₀ ψc := compactLp_core g₀ ψc
    rw [hscalar,hcore]
    exact hunique (fc ψc) (hfc ψc) (hfa ψc) t.property

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
