/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorH1MeasurableLength
import RicciFlow.Analysis.Sobolev.ScalarH1MetricTransport
import RicciFlow.Analysis.Sobolev.VectorH1MetricTransport
import DifferentialGeometry.Geometry.Metric.Family.Regularity.Pair
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Joint moving-metric native H1 physical length -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped Manifold ContDiff Topology InnerProductSpace NNReal ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.TensorMetric DifferentialGeometry.Geometry.Operator

private lemma continuous_dense_lipschitz {P V W S : Type*} [TopologicalSpace P]
    [NormedAddCommGroup V] [NormedAddCommGroup W] (R : P → V → W) {k : ℝ≥0}
    (hR : ∀ t, LipschitzWith k (R t)) (f : S → V) (hf : DenseRange f)
    (hc : ∀ s, Continuous (fun t => R t (f s))) :
    Continuous (fun p : P × V => R p.1 p.2) := by
  have hfixed (v : V) : Continuous (fun t => R t v) := by
    obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.mp (hf v)
    choose s hs using ha
    have herr : Tendsto (fun n => (k : ℝ) * dist (a n) v) atTop (𝓝 0) := by
      simpa using (hlim.dist (tendsto_const_nhds (x := v))).const_mul (k : ℝ)
    have hu : TendstoUniformly (fun n t => R t (a n)) (fun t => R t v) atTop := by
      apply Metric.tendstoUniformly_iff.mpr
      intro ε hε
      filter_upwards [herr.eventually (gt_mem_nhds hε)] with n hn t
      rw [dist_comm]
      exact ((hR t).dist_le_mul _ _).trans_lt hn
    exact hu.continuous (Eventually.of_forall fun n => by
      simpa only [← hs n] using hc (s n)).frequently
  apply continuous_iff_continuousAt.mpr
  intro p
  have herr : Tendsto (fun z : P × V => (k : ℝ) * dist z.2 p.2) (𝓝 p) (𝓝 0) := by
    simpa using ((continuous_snd.dist (continuous_const (y := p.2))).const_mul (k : ℝ)).tendsto p
  have hd : Tendsto (fun z : P × V => R z.1 z.2 - R z.1 p.2) (𝓝 p) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun z => norm_nonneg _) (fun z => by
      simpa only [dist_eq_norm] using (hR z.1).dist_le_mul z.2 p.2) herr
  change Tendsto _ (𝓝 p) (𝓝 _)
  simpa using hd.add (((hfixed p.2).comp continuous_fst).tendsto p)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
private lemma volume_le (q h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q h C) :
    riemannianVolumeMeasure I M h ≤
      ENNReal.ofReal (Real.sqrt (C ^ Module.finrank ℝ E)) • riemannianVolumeMeasure I M q :=
  volumeMeasure_le q h (lt_of_lt_of_le zero_lt_one hb.1) (fun x v => (hb.2 x (mem_univ x) v).2)

omit [I.Boundaryless] in
private def scalarBack (q h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q h C) :
    Lp ℝ 2 (riemannianVolumeMeasure I M h) →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M q) :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (volume_le h q (metricUniformEquivalentOn_symm hb))

omit [I.Boundaryless] in
private lemma scalarBack_ae (q h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q h C)
    (u : Lp ℝ 2 (riemannianVolumeMeasure I M h)) :
    scalarBack q h hb u =ᵐ[riemannianVolumeMeasure I M q] u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top _ u

private abbrev Core := compactlySupportedSmoothTangentSections (I := I) (M := M)

omit [I.Boundaryless] in
private def coreLength (h : SmoothRiemannianMetric I M) (X : Core (I := I) (M := M)) (x : M) :=
  Real.sqrt (h.inner x (X.val x) (X.val x))

omit [I.Boundaryless] in
private lemma core_memLp (q h : SmoothRiemannianMetric I M) (X : Core (I := I) (M := M)) :
    MemLp (coreLength h X) 2 (riemannianVolumeMeasure I M q) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) q
  have hc : Continuous (coreLength h X) :=
    (contMDiff_g_inner_of_smooth_sections h X.val X.val).continuous.sqrt
  apply hc.memLp_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (compactlySupportedSmoothTangentSections_support X)
  intro x hx
  apply subset_closure
  intro hz
  apply hx
  change Real.sqrt (h.inner x (X.val x) (X.val x)) = 0
  rw [hz]
  exact (congrArg Real.sqrt ((h.inner x (0 : TangentSpace I x)).map_zero)).trans Real.sqrt_zero

omit [I.Boundaryless] in
private def coreL2 (q h : SmoothRiemannianMetric I M) (X : Core (I := I) (M := M)) :
    Lp ℝ 2 (riemannianVolumeMeasure I M q) := (core_memLp q h X).toLp (coreLength h X)

omit [I.Boundaryless] in
private lemma coreL2_sub_norm_sq (q h k : SmoothRiemannianMetric I M)
    (X : Core (I := I) (M := M)) :
    ‖coreL2 q h X - coreL2 q k X‖ ^ 2 =
      ∫ x, (coreLength h X x - coreLength k X x) ^ 2 ∂riemannianVolumeMeasure I M q := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (coreL2 q h X) (coreL2 q k X),
    (core_memLp q h X).coeFn_toLp, (core_memLp q k X).coeFn_toLp] with x hx hn ht
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  change (coreL2 q h X - coreL2 q k X) x ^ 2 = _
  rw [hx, Pi.sub_apply]
  change (coreL2 q h X) x = _ at hn
  change (coreL2 q k X) x = _ at ht
  rw [hn, ht]

omit [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private lemma core_difference_bound (q h k : SmoothRiemannianMetric I M) {C : ℝ}
    (hh : MetricUniformEquivalentOn (univ : Set M) q h C)
    (hk : MetricUniformEquivalentOn (univ : Set M) q k C)
    (X : Core (I := I) (M := M)) (x : M) :
    (coreLength h X x - coreLength k X x) ^ 2 ≤ 4 * C * q.inner x (X.val x) (X.val x) := by
  have hs (m : SmoothRiemannianMetric I M)
      (hm : MetricUniformEquivalentOn (univ : Set M) q m C) :
      (coreLength m X x) ^ 2 ≤ C * q.inner x (X.val x) (X.val x) := by
    rw [coreLength, Real.sq_sqrt (metric_inner_self_nonneg m x _)]
    exact (hm.2 x (mem_univ x) _).2
  nlinarith only [hs h hh, hs k hk, sq_nonneg (coreLength h X x + coreLength k X x)]

omit [I.Boundaryless] in
private lemma coreL2_sq_convergence (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {D : RealTimeInterval} {K : Set ℝ} {C : ℝ}
    (hg : MetricFamilySmoothOn D g) (hKD : K ⊆ D.regular)
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (X : Core (I := I) (M := M)) (ts : ℕ → K) (t : K) (ht : Tendsto ts atTop (𝓝 t)) :
    Tendsto (fun n => ‖coreL2 q (g (ts n)) X - coreL2 q (g t) X‖ ^ 2) atTop (𝓝 0) := by
  simp only [coreL2_sub_norm_sq]
  have hcont (x : M) : Continuous (fun s : K => coreLength (g s) X x) :=
    ((hg.coeff_cont x (X.val x) (X.val x)).comp_continuous continuous_subtype_val
      (fun s => D.regular_subset (hKD s.property))).sqrt
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun x => (coreLength (g (ts n)) X x - coreLength (g t) X x) ^ 2)
      (riemannianVolumeMeasure I M q) := by
    exact ((core_memLp q (g (ts n)) X).aestronglyMeasurable.sub
      (core_memLp q (g t) X).aestronglyMeasurable).pow 2
  have hdom := tendsto_integral_of_dominated_convergence
    (μ := riemannianVolumeMeasure I M q)
    (F := fun n x => (coreLength (g (ts n)) X x - coreLength (g t) X x) ^ 2)
    (f := fun _ => (0 : ℝ)) (fun x => 4 * C * q.inner x (X.val x) (X.val x))
    hmeas
    ((integrable_vectorCore_mass q (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support X X).const_mul (4 * C))
    (fun n => ?_) ?_
  · simpa only [integral_zero] using hdom
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact core_difference_bound q (g (ts n)) (g t) (hb _ (ts n).property) (hb _ t.property) X x
  · filter_upwards with x
    have hh := ((hcont x).tendsto t |>.comp ht).sub_const (coreLength (g t) X x)
    simpa only [Function.comp_apply, sub_self, zero_pow (by decide : 2 ≠ 0)] using hh.pow 2

omit [I.Boundaryless] in
private lemma coreL2_continuous (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {D : RealTimeInterval} {K : Set ℝ} {C : ℝ}
    (hg : MetricFamilySmoothOn D g) (hKD : K ⊆ D.regular)
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (X : Core (I := I) (M := M)) : Continuous (fun t : K => coreL2 q (g t) X) := by
  apply continuous_iff_seqContinuous.mpr
  intro ts t ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp
    (coreL2_sq_convergence q g hg hKD hb X ts t ht)
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hh

omit [I.Boundaryless] in
private def physical (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (N : ∀ t : K, TensorL2 1 0 (g t) → Lp ℝ 2 (riemannianVolumeMeasure I M (g t)))
    (t : K) (u : TensorL2 1 0 q) : Lp ℝ 2 (riemannianVolumeMeasure I M q) :=
  scalarBack q (g t) (hb t t.property) (N t (vectorL2MetricEquiv q (g t) (hb t t.property) u))

omit [I.Boundaryless] in
private lemma physical_core (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (N : ∀ t : K, TensorL2 1 0 (g t) → Lp ℝ 2 (riemannianVolumeMeasure I M (g t)))
    (hcore : ∀ (t : K) (S : SmoothCcTensor (g t) 1 0),
      N t (S : TensorL2 1 0 (g t)) =ᵐ[riemannianVolumeMeasure I M (g t)]
        (fun x => Real.sqrt ((g t).inner x (reconstructVectorField (g t) S x)
          (reconstructVectorField (g t) S x))))
    (t : K) (X : Core (I := I) (M := M)) :
    physical q g hb N t (compactTangentTensorEquiv q X : TensorL2 1 0 q) = coreL2 q (g t) X := by
  rw [physical, vectorL2MetricEquiv_tangent]
  apply Lp.ext
  have hn := hcore t (compactTangentTensorEquiv (g t) X)
  simp only [compactTangentTensorEquiv_apply] at hn
  erw [reconstructVectorField_vectorCoreToTensor] at hn
  have ha := (Measure.absolutelyContinuous_of_le_smul
    (volume_le (g t) q (metricUniformEquivalentOn_symm (hb t t.property)))).ae_eq hn
  exact (scalarBack_ae q (g t) (hb t t.property) _).trans
    (ha.trans (core_memLp q (g t) X).coeFn_toLp.symm)

omit [I.Boundaryless] in
private lemma physical_lipschitz (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (N : ∀ t : K, TensorL2 1 0 (g t) → Lp ℝ 2 (riemannianVolumeMeasure I M (g t)))
    (hN : ∀ t, LipschitzWith 1 (N t)) :
    ∃ k : ℝ≥0, ∀ t, LipschitzWith k (physical q g hb N t) := by
  let V := ENNReal.ofReal (Real.sqrt (C ^ Module.finrank ℝ E))
  let a := max (V.toReal ^ (1 / (2 : ℝ≥0∞)).toReal) 0
  let b := |Real.sqrt (C ^ Module.finrank ℝ E) * C| + 1
  have ha : 0 ≤ a := le_max_right _ _
  have hbpos : 0 ≤ b := by dsimp only [b]; positivity
  refine ⟨⟨a * b, mul_nonneg ha hbpos⟩, ?_⟩
  intro t
  let F := vectorL2MetricEquiv q (g t) (hb t t.property)
  let A := scalarBack q (g t) (hb t t.property)
  have hAb : ‖A‖ ≤ a := (Lp.norm_LpToLpOfMeasureLeSMul_le ENNReal.ofReal_ne_top
    (volume_le (g t) q (metricUniformEquivalentOn_symm (hb t t.property)))).trans (le_max_left _ _)
  have hFb (v : TensorL2 1 0 q) : ‖F v‖ ≤ b * ‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hbpos (norm_nonneg _))).mp
    rw [mul_pow]
    have hh := (vectorL2MetricEquiv_norm_sq_le q (g t) (hb t t.property)).1 v
    have hc : Real.sqrt (C ^ Module.finrank ℝ E) * C ≤ b ^ 2 := by
      dsimp only [b]
      nlinarith only [le_abs_self (Real.sqrt (C ^ Module.finrank ℝ E) * C),
        abs_nonneg (Real.sqrt (C ^ Module.finrank ℝ E) * C),
        sq_nonneg |Real.sqrt (C ^ Module.finrank ℝ E) * C|]
    exact hh.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  apply LipschitzWith.of_dist_le_mul
  intro v w
  change dist (A (N t (F v))) (A (N t (F w))) ≤ (a * b) * dist v w
  rw [dist_eq_norm, ← map_sub]
  have hn := (hN t).dist_le_mul (F v) (F w)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hn
  calc
    ‖A (N t (F v) - N t (F w))‖ ≤ a * ‖N t (F v) - N t (F w)‖ :=
      (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hAb (norm_nonneg _))
    _ ≤ a * ‖F (v - w)‖ := by rw [map_sub]; exact mul_le_mul_of_nonneg_left hn ha
    _ ≤ a * (b * ‖v - w‖) := mul_le_mul_of_nonneg_left (hFb _) ha
    _ = (a * b) * dist v w := by rw [dist_eq_norm, mul_assoc]

omit [I.Boundaryless] in
private lemma physical_continuous (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {D : RealTimeInterval} {K : Set ℝ} {C : ℝ}
    (hg : MetricFamilySmoothOn D g) (hKD : K ⊆ D.regular)
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (N : ∀ t : K, TensorL2 1 0 (g t) → Lp ℝ 2 (riemannianVolumeMeasure I M (g t)))
    (hN : ∀ t, LipschitzWith 1 (N t))
    (hcore : ∀ (t : K) (S : SmoothCcTensor (g t) 1 0),
      N t (S : TensorL2 1 0 (g t)) =ᵐ[riemannianVolumeMeasure I M (g t)]
        (fun x => Real.sqrt ((g t).inner x (reconstructVectorField (g t) S x)
          (reconstructVectorField (g t) S x)))) :
    Continuous (fun p : K × TensorL2 1 0 q => physical q g hb N p.1 p.2) := by
  obtain ⟨k, hk⟩ := physical_lipschitz q g hb N hN
  apply continuous_dense_lipschitz _ hk _ (denseRange_compactTangentTensorL2 q)
  intro X
  simpa only [physical_core q g hb N hcore] using coreL2_continuous q g hg hKD hb X

private lemma scalarBack_h1 (q h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q h C) (b : TensorH1Compl h 0 0) :
    scalarBack q h hb (scalarH1ToL2 h b) =
      scalarH1ToL2 q ((scalarH1MetricEquiv q h hb).symm b) := by
  apply Lp.ext
  have he := (scalarH1MetricEquiv_ae q h hb ((scalarH1MetricEquiv q h hb).symm b)).1
  rw [ContinuousLinearEquiv.apply_symm_apply] at he
  exact (scalarBack_ae q h hb _).trans he

private lemma lift_bound (q h : SmoothRiemannianMetric I M) {C B : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q h C)
    (hA : VectorConnectionBound q h B) (a : TensorH1Compl q 1 0) (b : TensorH1Compl h 0 0)
    (hn : ‖b‖ ≤ ‖vectorH1MetricEquiv q h hb hA a‖) :
    let S := Real.sqrt (C ^ Module.finrank ℝ E) * C
    let V := Real.sqrt (C ^ Module.finrank ℝ E) *
      (C + 2 * (Module.finrank ℝ E : ℝ) * C ^ 2 * (1 + B ^ 2))
    ‖(scalarH1MetricEquiv q h hb).symm b‖ ≤ (|S * V| + 1) * ‖a‖ := by
  intro S V
  have hC : 0 ≤ C := le_trans zero_le_one hb.1
  have hS : 0 ≤ S := mul_nonneg (Real.sqrt_nonneg _) hC
  have h₁ := (scalarH1MetricEquiv_norm_sq_le q h hb).2 b
  have h₂ := (vectorH1MetricEquiv_norm_sq_le q h hb hA).1 a
  change ‖vectorH1MetricEquiv q h hb hA a‖ ^ 2 ≤ V * ‖a‖ ^ 2 at h₂
  have hn' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn
  have hsq : ‖(scalarH1MetricEquiv q h hb).symm b‖ ^ 2 ≤ S * V * ‖a‖ ^ 2 :=
    h₁.trans ((mul_le_mul_of_nonneg_left hn' hS).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h₂ hS))
  have hcoef : S * V ≤ (|S * V| + 1) ^ 2 := by
    nlinarith only [le_abs_self (S * V), abs_nonneg (S * V), sq_nonneg |S * V|]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).mp
  rw [mul_pow]
  exact hsq.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))

private lemma lift_continuous (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {D : RealTimeInterval} {K : Set ℝ} {C : ℝ}
    (hg : MetricFamilySmoothOn D g) (hKD : K ⊆ D.regular)
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (N : ∀ t : K, TensorL2 1 0 (g t) → Lp ℝ 2 (riemannianVolumeMeasure I M (g t)))
    (hN : ∀ t, LipschitzWith 1 (N t))
    (hcore : ∀ (t : K) (S : SmoothCcTensor (g t) 1 0),
      N t (S : TensorL2 1 0 (g t)) =ᵐ[riemannianVolumeMeasure I M (g t)]
        (fun x => Real.sqrt ((g t).inner x (reconstructVectorField (g t) S x)
          (reconstructVectorField (g t) S x))))
    (L : K × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
    (hproj : ∀ p, scalarH1ToL2 q (L p) =
      physical q g hb N p.1 (TensorH1ComplToTensorL2 q 1 0 p.2)) :
    Continuous (fun p => scalarH1ToL2 q (L p)) := by
  have hc := (physical_continuous q g hg hKD hb N hN hcore).comp
    (continuous_fst.prodMk ((TensorH1ComplToTensorL2 q 1 0).continuous.comp continuous_snd))
  exact hc.congr (fun p => (hproj p).symm)

/-- Actual moving lengths admit native Bochner H1 lifts with sharp slice energy. -/
theorem exists_moving_vector_h1_length
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {D : RealTimeInterval} {K : Set ℝ} {C B : ℝ}
    (hg : MetricFamilySmoothOn D g) (hKD : K ⊆ D.regular)
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∃ (N : ∀ t : K, TensorL2 1 0 (g t) → Lp ℝ 2 (riemannianVolumeMeasure I M (g t)))
        (L : K × TensorH1Compl q 1 0 → TensorH1Compl q 0 0),
        (∀ t, LipschitzWith 1 (N t) ∧ ∀ S : SmoothCcTensor (g t) 1 0,
          N t (S : TensorL2 1 0 (g t)) =ᵐ[riemannianVolumeMeasure I M (g t)]
            (fun x => Real.sqrt ((g t).inner x (reconstructVectorField (g t) S x)
              (reconstructVectorField (g t) S x)))) ∧
        Continuous (fun p => scalarH1ToL2 q (L p)) ∧
        @Measurable _ _ (borel _) (borel _) L ∧
        (∀ (t : K) (a : TensorH1Compl q 1 0),
          let v := vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a
          let b := scalarH1MetricEquiv q (g t) (hb t t.property) (L (t, a))
          scalarH1ToL2 (g t) b = N t (TensorH1ComplToTensorL2 (g t) 1 0 v) ∧
          ‖L (t, a)‖ ≤ A * ‖a‖ ∧
          Integrable (fun x => (g t).inner x (scalarGlobalGradient (g t) b x)
            (scalarGlobalGradient (g t) b x)) (riemannianVolumeMeasure I M (g t)) ∧
          (∫ x, (g t).inner x (scalarGlobalGradient (g t) b x)
            (scalarGlobalGradient (g t) b x) ∂riemannianVolumeMeasure I M (g t)) ≤
            ‖tensorCovGradL2Compl (g t) 1 0 v‖ ^ 2) ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (τ : Ω → K), Measurable τ →
          ∀ (u : Ω → TensorH1Compl q 1 0), MemLp u 2 μ →
            MemLp (fun r => L (τ r, u r)) 2 μ ∧
            (∫ r, ‖L (τ r, u r)‖ ^ 2 ∂μ) ≤ A ^ 2 * ∫ r, ‖u r‖ ^ 2 ∂μ
    := by
  classical
  let : MeasurableSpace (TensorH1Compl q 1 0) := borel _
  let : BorelSpace (TensorH1Compl q 1 0) := ⟨rfl⟩
  let : MeasurableSpace (TensorH1Compl q 0 0) := borel _
  let : BorelSpace (TensorH1Compl q 0 0) := ⟨rfl⟩
  choose N hN hNu using fun t : K => VectorPhysicalNorm.exists_unique_physical_vector_norm (g t)
  choose length hlength hlengthUnique using fun (t : K) (a : TensorH1Compl (g t) 1 0) =>
    exists_unique_vector_length_h1 (g t) (N t) (hN t).1 (hN t).2.1 a
  let G := fun t : K => vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property)
  let L := fun p : K × TensorH1Compl q 1 0 =>
    (scalarH1MetricEquiv q (g p.1) (hb p.1 p.1.property)).symm (length p.1 (G p.1 p.2))
  have hproj (p : K × TensorH1Compl q 1 0) : scalarH1ToL2 q (L p) =
      physical q g hb N p.1 (TensorH1ComplToTensorL2 q 1 0 p.2) := by
    dsimp only [L]
    rw [← scalarBack_h1, (hlength p.1 (G p.1 p.2)).1]
    unfold physical
    congr 1
    congr 1
    exact congrArg (fun F : TensorH1Compl q 1 0 →L[ℝ] TensorL2 1 0 (g p.1) => F p.2)
      (vectorH1MetricEquiv_toL2 q (g p.1) (hb p.1 p.1.property) (hA p.1 p.1.property))
  have hc := lift_continuous q g hg hKD hb N (fun t => (hN t).1)
    (fun t => (hN t).2.1) L hproj
  have hm : Measurable L :=
    ((scalarH1ToL2 q).continuous.measurableEmbedding
      (scalarH1ToL2_injective q)).measurable_comp_iff.mp hc.measurable
  let S := Real.sqrt (C ^ Module.finrank ℝ E) * C
  let V := Real.sqrt (C ^ Module.finrank ℝ E) *
    (C + 2 * (Module.finrank ℝ E : ℝ) * C ^ 2 * (1 + B ^ 2))
  let A := |S * V| + 1
  have hA1 : 1 ≤ A := le_add_of_nonneg_left (abs_nonneg _)
  have hAn : 0 ≤ A := zero_le_one.trans hA1
  have hbound (t : K) (a : TensorH1Compl q 1 0) : ‖L (t, a)‖ ≤ A * ‖a‖ :=
    lift_bound q (g t) (hb t t.property) (hA t t.property) a (length t (G t a))
      (hlength t (G t a)).2.1
  refine ⟨A, hA1, N, L, fun t => ⟨(hN t).1, (hN t).2.1⟩, hc,
    hm.mono prod_le_borel_prod le_rfl, ?_, ?_⟩
  · intro t a v b
    have he : b = length t (G t a) :=
      (scalarH1MetricEquiv q (g t) (hb t t.property)).apply_symm_apply _
    rw [he]
    exact ⟨(hlength t (G t a)).1, hbound t a, (hlength t (G t a)).2.2⟩
  · intro Ω _ μ τ hτ u hu
    have hmeas : AEStronglyMeasurable (fun r => L (τ r, u r)) μ :=
      (hm.comp_aemeasurable
        (hτ.aemeasurable.prodMk hu.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    have hmem : MemLp (fun r => L (τ r, u r)) 2 μ :=
      (hu.norm.const_mul A).mono' hmeas (ae_of_all _ fun r => hbound (τ r) (u r))
    refine ⟨hmem, ?_⟩
    have hi := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
    have hj := (memLp_two_iff_integrable_sq_norm hmeas).mp hmem
    rw [← integral_const_mul]
    apply integral_mono hj (hi.const_mul (A ^ 2))
    intro r
    have hh := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hAn (norm_nonneg _))).mpr
      (hbound (τ r) (u r))
    simpa only [mul_pow] using hh

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
