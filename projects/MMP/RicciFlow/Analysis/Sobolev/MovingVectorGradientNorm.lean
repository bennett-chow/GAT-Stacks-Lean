/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorGradientPhysicalLocality
import RicciFlow.Analysis.Sobolev.MovingVectorH1Length
import RicciFlow.Geometry.Measure.VectorDirichletForm

/-! # Moving covariant-gradient norm in the original reference scalar L2 space -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.TensorMetric DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology InnerProductSpace NNReal ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
private lemma scalar_family_continuous {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {K : Set ℝ} (F : K → Lp ℝ 2 μ) (f : K → X → ℝ)
    (hF : ∀ t, F t =ᵐ[μ] f t) (hc : ∀ x, Continuous (fun t => f t x))
    (b : X → ℝ) (hb : Integrable b μ)
    (hdom : ∀ s t x, (f s x - f t x) ^ 2 ≤ b x) : Continuous F := by
  have he (s t : K) : ‖F s - F t‖ ^ 2 = ∫ x, (f s x - f t x) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (F s) (F t), hF s, hF t] with x hx hs ht
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [hx, Pi.sub_apply, hs, ht]
  apply continuous_iff_seqContinuous.mpr
  intro ts t ht
  have hm (s : K) : AEStronglyMeasurable (f s) μ :=
    (Lp.aestronglyMeasurable (F s)).congr (hF s)
  have hh : Tendsto (fun n => ‖F (ts n) - F t‖ ^ 2) atTop (𝓝 0) := by
    simp only [he]
    have hd := tendsto_integral_of_dominated_convergence b
      (F := fun n x => (f (ts n) x - f t x) ^ 2)
      (fun n => ((hm (ts n)).sub (hm t)).pow 2) hb
      (fun n => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f (ts n) x - f t x))]
        exact hdom (ts n) t x)
      (f := fun _ => (0 : ℝ)) (ae_of_all _ fun x => by
        have hx := ((hc x).tendsto t |>.comp ht).sub_const (f t x)
        simpa only [Function.comp_apply, sub_self, zero_pow (by decide : 2 ≠ 0)] using hx.pow 2)
    simpa only [integral_zero] using hd
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hh
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using h

private lemma uniform_lipschitz_memLp {V W : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W] {K : Set ℝ}
    (R : K → V → W) (hc : Continuous (fun p : K × V => R p.1 p.2))
    (k : ℝ≥0) (hLip0 : ∀ t, LipschitzWith k (R t)) (hzero : ∀ t, R t 0 = 0) :
    ∃ A : ℝ≥0, 1 ≤ A ∧
      (∀ t, LipschitzWith A (R t) ∧ ∀ a, ‖R t a‖ ≤ (A : ℝ) * ‖a‖) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (τ : Ω → K), Measurable τ →
        ∀ (u : Ω → V), MemLp u 2 μ →
          MemLp (fun r => R (τ r) (u r)) 2 μ ∧
          (∫ r, ‖R (τ r) (u r)‖ ^ 2 ∂μ) ≤ (A : ℝ) ^ 2 * ∫ r, ‖u r‖ ^ 2 ∂μ := by
  let A : ℝ≥0 := max 1 k
  have hLip (t : K) : LipschitzWith A (R t) := (hLip0 t).weaken (le_max_right _ _)
  have hbound (t : K) (a : V) : ‖R t a‖ ≤ (A : ℝ) * ‖a‖ := by
    simpa only [hzero, dist_zero_right] using (hLip t).dist_le_mul a 0
  refine ⟨A, le_max_left _ _, fun t => ⟨hLip t, hbound t⟩, ?_⟩
  intro Ω _ μ τ hτ u hu
  have hm : AEStronglyMeasurable (fun r => R (τ r) (u r)) μ :=
    hc.comp_aestronglyMeasurable (hτ.aestronglyMeasurable.prodMk hu.aestronglyMeasurable)
  have hmem : MemLp (fun r => R (τ r) (u r)) 2 μ :=
    (hu.norm.const_mul (A : ℝ)).mono' hm (ae_of_all _ fun r => hbound (τ r) (u r))
  refine ⟨hmem, ?_⟩
  have hi := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hj := (memLp_two_iff_integrable_sq_norm hm).mp hmem
  rw [← integral_const_mul]
  apply integral_mono hj (hi.const_mul ((A : ℝ) ^ 2))
  intro r
  have hh := (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg A.coe_nonneg (norm_nonneg _))).mpr (hbound (τ r) (u r))
  simpa only [mul_pow] using hh

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual moving covariant-gradient length, viewed in the original reference volume. -/
def vectorMetricFamilyGradientNorm
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C B : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (t : K) (a : TensorH1Compl q 1 0) : Lp ℝ 2 (riemannianVolumeMeasure I M q) :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
    (volumeMeasure_le (g t) q (lt_of_lt_of_le zero_lt_one
      (metricUniformEquivalentOn_symm (hb t t.property)).1)
      (fun x v => ((metricUniformEquivalentOn_symm (hb t t.property)).2 x (mem_univ x) v).2))
    ((TensorPhysicalNorm.exists_unique_physical_tensor11_norm (g t)).choose
      (tensorCovGradL2Compl (g t) 1 0
        (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a)))

open DifferentialGeometry.Tensor0SBundle
open private energy mass energy_comparison integrable_energy integrable_mass from
  RicciFlow.Analysis.Sobolev.VectorH1MetricTransport
open private covariant_pair from RicciFlow.Analysis.Sobolev.VectorQuotientEnergy
open private covariant_eq_zero_off_support from RicciFlow.Geometry.Measure.VectorDirichletForm
open private scalarBack scalarBack_ae volume_le continuous_dense_lipschitz from
  RicciFlow.Analysis.Sobolev.MovingVectorH1Length
open private gradient_norm_core from RicciFlow.Analysis.Sobolev.VectorGradientPhysicalLocality

private abbrev Core := compactlySupportedSmoothTangentSections (I := I) (M := M)

private def coreLength (h : SmoothRiemannianMetric I M)
    (X : Core (I := I) (M := M)) (x : M) := Real.sqrt (energy h X X x)

private lemma core_memLp (q h : SmoothRiemannianMetric I M) (X : Core (I := I) (M := M)) :
    MemLp (coreLength h X) 2 (riemannianVolumeMeasure I M q) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) q
  have he : Continuous (fun x => energy h X X x) :=
    (SmoothCcTensor.continuous_inner_self (covGrad h 1 0 (compactTangentTensorEquiv h X))).congr
      (fun x => covariant_pair h X X x)
  apply he.sqrt.memLp_of_hasCompactSupport
  apply HasCompactSupport.intro (compactlySupportedSmoothTangentSections_support X)
  intro x hx
  dsimp only [coreLength, energy]
  rw [covariant_eq_zero_off_support h X.val hx]
  simp [MetricFiberData.inner]

private def coreL2 (q h : SmoothRiemannianMetric I M) (X : Core (I := I) (M := M)) :
    Lp ℝ 2 (riemannianVolumeMeasure I M q) := (core_memLp q h X).toLp (coreLength h X)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma core_difference_bound (q h k : SmoothRiemannianMetric I M) {C B : ℝ}
    (hh : MetricUniformEquivalentOn (univ : Set M) q h C)
    (hk : MetricUniformEquivalentOn (univ : Set M) q k C)
    (hAh : VectorConnectionBound q h B) (hAk : VectorConnectionBound q k B)
    (X : Core (I := I) (M := M)) (x : M) :
    (coreLength h X x - coreLength k X x) ^ 2 ≤
      8 * (Module.finrank ℝ E : ℝ) * C ^ 2 * (energy q X X x + B ^ 2 * mass q X X x) := by
  have hs (m : SmoothRiemannianMetric I M)
      (hm : MetricUniformEquivalentOn (univ : Set M) q m C)
      (hAm : VectorConnectionBound q m B) :
      (coreLength m X x) ^ 2 ≤ 2 * (Module.finrank ℝ E : ℝ) * C ^ 2 *
        (energy q X X x + B ^ 2 * mass q X X x) := by
    rw [coreLength, Real.sq_sqrt ((MetricFiberData.hom _ _).inner_nonneg _)]
    exact energy_comparison q m hm hAm X x
  nlinarith only [hs h hh hAh, hs k hk hAk,
    sq_nonneg (coreLength h X x + coreLength k X x)]

omit [SigmaCompactSpace M] in
private lemma coreLength_time_continuous
    (g : ℝ → SmoothRiemannianMetric I M) {D : RealTimeInterval} {K : Set ℝ}
    (hg : MetricFamilySmoothOn D g) (hKD : K ⊆ D.regular)
    (X : Core (I := I) (M := M)) (x : M) :
    Continuous (fun s : K => coreLength (g s) X x) := by
  exact ((hg.covariantEnergyPair_jointContMDiffOn X.val X.val).continuousOn.comp_continuous
    (continuous_const.prodMk continuous_subtype_val)
    (fun s : K => ⟨mem_univ x, hKD s.property⟩)).sqrt

private lemma coreL2_continuous (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {D : RealTimeInterval} {K : Set ℝ} {C B : ℝ}
    (hg : MetricFamilySmoothOn D g) (hKD : K ⊆ D.regular)
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (X : Core (I := I) (M := M)) : Continuous (fun t : K => coreL2 q (g t) X) := by
  have hmajorant : Integrable
      (fun x => 8 * (Module.finrank ℝ E : ℝ) * C ^ 2 *
        (energy q X X x + B ^ 2 * mass q X X x)) (riemannianVolumeMeasure I M q) := by
    apply Integrable.const_mul
    apply Integrable.add
    · exact integrable_energy q X X
    · exact (integrable_mass q X X).const_mul (B ^ 2)
  apply scalar_family_continuous (riemannianVolumeMeasure I M q)
    (fun t : K => coreL2 q (g t) X) (fun t : K => coreLength (g t) X)
    (fun t => (core_memLp q (g t) X).coeFn_toLp)
    (coreLength_time_continuous g hg hKD X)
    (fun x => 8 * (Module.finrank ℝ E : ℝ) * C ^ 2 *
      (energy q X X x + B ^ 2 * mass q X X x))
    hmajorant
  intro s t x
  exact core_difference_bound q (g s) (g t) (hb _ s.property) (hb _ t.property)
    (hA _ s.property) (hA _ t.property) X x

private lemma gradient_norm_core_eq (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C B : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (t : K) (X : Core (I := I) (M := M)) :
    vectorMetricFamilyGradientNorm q g hb hA t
      (smoothToTensorH1Compl q 1 0 ⟨compactTangentTensorEquiv q X⟩) = coreL2 q (g t) X := by
  change scalarBack q (g t) (hb t t.property)
    ((TensorPhysicalNorm.exists_unique_physical_tensor11_norm (g t)).choose
      (tensorCovGradL2Compl (g t) 1 0
        (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property)
          (smoothToTensorH1Compl q 1 0 ⟨compactTangentTensorEquiv q X⟩)))) = _
  rw [vectorH1MetricEquiv_core]
  apply Lp.ext
  have hn := gradient_norm_core (g t) X
  have ha := (Measure.absolutelyContinuous_of_le_smul
    (volume_le (g t) q (metricUniformEquivalentOn_symm (hb t t.property)))).ae_eq hn
  exact (scalarBack_ae q (g t) (hb t t.property) _).trans
    (ha.trans (core_memLp q (g t) X).coeFn_toLp.symm)

private lemma gradient_norm_lipschitz (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C B : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B) :
    ∃ k : ℝ≥0, ∀ t, LipschitzWith k (vectorMetricFamilyGradientNorm q g hb hA t) := by
  let V := ENNReal.ofReal (Real.sqrt (C ^ Module.finrank ℝ E))
  let a := max (V.toReal ^ (1 / (2 : ℝ≥0∞)).toReal) 0
  let Q := Real.sqrt (C ^ Module.finrank ℝ E) *
    (C + 2 * (Module.finrank ℝ E : ℝ) * C ^ 2 * (1 + B ^ 2))
  let b := |Q| + 1
  have ha : 0 ≤ a := le_max_right _ _
  have hbpos : 0 ≤ b := by dsimp only [b]; positivity
  refine ⟨⟨a * b, mul_nonneg ha hbpos⟩, ?_⟩
  intro t
  let Ht := vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property)
  let F := (tensorCovGradL2Compl (g t) 1 0).comp Ht.toContinuousLinearMap
  let A := scalarBack q (g t) (hb t t.property)
  let N := (TensorPhysicalNorm.exists_unique_physical_tensor11_norm (g t)).choose
  have hN := (TensorPhysicalNorm.exists_unique_physical_tensor11_norm (g t)).choose_spec.1.1
  have hAb : ‖A‖ ≤ a := (Lp.norm_LpToLpOfMeasureLeSMul_le ENNReal.ofReal_ne_top
    (volume_le (g t) q (metricUniformEquivalentOn_symm (hb t t.property)))).trans (le_max_left _ _)
  have hFb (v : TensorH1Compl q 1 0) : ‖F v‖ ≤ b * ‖v‖ := by
    apply (tensorCovGradL2Compl_apply_norm_le (g t) 1 0 (Ht v)).trans
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hbpos (norm_nonneg _))).mp
    rw [mul_pow]
    have hh := (vectorH1MetricEquiv_norm_sq_le q (g t) (hb t t.property)
      (hA t t.property)).1 v
    have hc : Q ≤ b ^ 2 := by
      dsimp only [b]
      nlinarith only [le_abs_self Q, abs_nonneg Q, sq_nonneg |Q|]
    exact hh.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  apply LipschitzWith.of_dist_le_mul
  intro v w
  change dist (A (N (F v))) (A (N (F w))) ≤ (a * b) * dist v w
  rw [dist_eq_norm, ← map_sub]
  have hn := hN.dist_le_mul (F v) (F w)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hn
  calc
    ‖A (N (F v) - N (F w))‖ ≤ a * ‖N (F v) - N (F w)‖ :=
      (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hAb (norm_nonneg _))
    _ ≤ a * ‖F (v - w)‖ := by rw [map_sub]; exact mul_le_mul_of_nonneg_left hn ha
    _ ≤ a * (b * ‖v - w‖) := mul_le_mul_of_nonneg_left (hFb _) ha
    _ = (a * b) * dist v w := by rw [dist_eq_norm, mul_assoc]

private lemma gradient_norm_zero (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C B : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B) (t : K) :
    vectorMetricFamilyGradientNorm q g hb hA t 0 = 0 := by
  have hn : (TensorPhysicalNorm.exists_unique_physical_tensor11_norm (g t)).choose 0 = 0 := by
    apply norm_eq_zero.mp
    rw [(TensorPhysicalNorm.exists_unique_physical_tensor11_norm (g t)).choose_spec.1.2.2.1
      (0 : TensorL2 1 1 (g t)) |>.1, norm_zero]
  dsimp only [vectorMetricFamilyGradientNorm]
  rw [map_zero, map_zero, hn, map_zero]

private lemma gradient_norm_continuous
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {D : RealTimeInterval} {K : Set ℝ} {C B : ℝ}
    (hg : MetricFamilySmoothOn D g) (hKD : K ⊆ D.regular)
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B) :
    Continuous (fun p : K × TensorH1Compl q 1 0 =>
      vectorMetricFamilyGradientNorm q g hb hA p.1 p.2) := by
  obtain ⟨k, hk⟩ := gradient_norm_lipschitz q g hb hA
  apply continuous_dense_lipschitz _ hk _ (denseRange_compactTangentTensorH1 q)
  intro X
  change Continuous (fun t : K => vectorMetricFamilyGradientNorm q g hb hA t
    (smoothToTensorH1Compl q 1 0 ⟨compactTangentTensorEquiv q X⟩))
  simpa only [gradient_norm_core_eq] using coreL2_continuous q g hg hKD hb hA X

/-- The actual moving gradient norm is jointly continuous and preserves time L2. -/
theorem vectorMetricFamilyGradientNorm_continuous_memLp
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {D : RealTimeInterval} {K : Set ℝ} {C B : ℝ}
    (hg : MetricFamilySmoothOn D g) (hKD : K ⊆ D.regular)
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B) :
    let R := vectorMetricFamilyGradientNorm q g hb hA
    Continuous (fun p : K × TensorH1Compl q 1 0 => R p.1 p.2) ∧
    ∃ A : ℝ≥0, 1 ≤ A ∧
      (∀ t, LipschitzWith A (R t) ∧ ∀ a, ‖R t a‖ ≤ (A : ℝ) * ‖a‖) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (τ : Ω → K), Measurable τ →
        ∀ (u : Ω → TensorH1Compl q 1 0), MemLp u 2 μ →
          MemLp (fun r => R (τ r) (u r)) 2 μ ∧
          (∫ r, ‖R (τ r) (u r)‖ ^ 2 ∂μ) ≤ (A : ℝ) ^ 2 * ∫ r, ‖u r‖ ^ 2 ∂μ := by
  intro R
  obtain ⟨k, hk⟩ := gradient_norm_lipschitz q g hb hA
  have hc := gradient_norm_continuous q g hg hKD hb hA
  exact ⟨hc, uniform_lipschitz_memLp R hc k hk (gradient_norm_zero q g hb hA)⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
