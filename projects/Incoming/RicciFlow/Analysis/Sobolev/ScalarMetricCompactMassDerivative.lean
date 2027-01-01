/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarWeakEvolutionTimeTesting
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Compact physical scalar mass differentiation

A fixed compact spatial coefficient gives an operator-norm derivative of the
actual moving-volume bilinear form on native scalar L².
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
section Multiplication
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma mul_mem (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f : Lp ℝ 2 μ) :
    MemLp (fun x => φ x * f x) 2 μ :=
  (Lp.memLp f).of_le_mul (hm.mul (Lp.aestronglyMeasurable f))
    (ae_of_all _ fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))

private def mulLp (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (mul_mem φ hm hb f).toLp _

private lemma mulLp_ae (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f : Lp ℝ 2 μ) :
    mulLp φ hm hb f =ᵐ[μ] fun x => φ x * f x := MemLp.coeFn_toLp _

private lemma mulLp_bound (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f : Lp ℝ 2 μ) :
    ‖mulLp φ hm hb f‖ ≤ B * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mulLp_ae φ hm hb f] with x hx
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)

private def mulOp (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous {
    toFun := mulLp φ hm hb
    map_add' := by
      intro f h
      apply Lp.ext
      filter_upwards [mulLp_ae φ hm hb (f+h),mulLp_ae φ hm hb f,
        mulLp_ae φ hm hb h,Lp.coeFn_add f h,
        Lp.coeFn_add (mulLp φ hm hb f) (mulLp φ hm hb h)] with x h1 h2 h3 h4 h5
      simp only [h1,h5,Pi.add_apply,h2,h3,h4,mul_add]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [mulLp_ae φ hm hb (c • f),mulLp_ae φ hm hb f,
        Lp.coeFn_smul c f,Lp.coeFn_smul c (mulLp φ hm hb f)] with x h1 h2 h3 h4
      simp only [h1,h4,Pi.smul_apply,h2,h3,smul_eq_mul,RingHom.id_apply]
      ring } B (mulLp_bound φ hm hb)

private lemma mulOp_ae (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f : Lp ℝ 2 μ) :
    mulOp φ hm hb f =ᵐ[μ] fun x => φ x * f x := mulLp_ae φ hm hb f

private lemma mulOp_bound (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, ‖φ x‖ ≤ B) : ‖mulOp φ hm hb‖ ≤ B :=
  LinearMap.mkContinuous_norm_le _ hB _

private lemma mulOp_inner (φ : X → ℝ) (hm : AEStronglyMeasurable φ μ)
    {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) (f h : Lp ℝ 2 μ) :
    ⟪mulOp φ hm hb f,h⟫_ℝ = ∫ x, φ x * (f x * h x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mulOp_ae φ hm hb f] with x hx
  simp only [Real.inner_apply,hx]
  ring

end Multiplication

section Coefficients
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} {S : Set X} [CompactSpace S]

private def extendCoeff (c : C(S, ℝ)) (x : X) : ℝ := by
  classical
  exact if h : x ∈ S then c ⟨x,h⟩ else 0

omit [CompactSpace S] in
private lemma extendCoeff_meas (hS : MeasurableSet S) (c : C(S, ℝ)) :
    Measurable (extendCoeff c) := by
  classical
  exact c.continuous.measurable.dite measurable_const hS

omit [MeasurableSpace X] [BorelSpace X] in
private lemma extendCoeff_bound (c : C(S, ℝ)) (x : X) : ‖extendCoeff c x‖ ≤ ‖c‖ := by
  classical
  unfold extendCoeff
  split_ifs with h
  · exact c.norm_coe_le_norm ⟨x,h⟩
  · simp

private def coefficientMul (hS : MeasurableSet S) (c : C(S, ℝ)) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  mulOp (extendCoeff c) (extendCoeff_meas hS c).aestronglyMeasurable (extendCoeff_bound c)

private lemma coefficientMul_ae (hS : MeasurableSet S) (c : C(S, ℝ)) (f : Lp ℝ 2 μ) :
    coefficientMul hS c f =ᵐ[μ] fun x => extendCoeff c x * f x :=
  mulOp_ae _ _ _ _

private lemma coefficientMul_add (hS : MeasurableSet S) (c d : C(S, ℝ)) :
    coefficientMul (μ := μ) hS (c+d) = coefficientMul hS c + coefficientMul hS d := by
  classical
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [coefficientMul_ae hS (c+d) f, coefficientMul_ae hS c f,
    coefficientMul_ae hS d f,
    Lp.coeFn_add (coefficientMul (μ := μ) hS c f) (coefficientMul hS d f)] with x ha hb hc hd
  change (coefficientMul hS (c+d) f : X → ℝ) x =
    ((coefficientMul hS c f + coefficientMul hS d f : Lp ℝ 2 μ) : X → ℝ) x
  rw [ha,hd]
  simp only [Pi.add_apply,hb,hc]
  simp only [extendCoeff]
  split_ifs <;> simp [add_mul]

private lemma coefficientMul_smul (hS : MeasurableSet S) (r : ℝ) (c : C(S, ℝ)) :
    coefficientMul (μ := μ) hS (r • c) = r • coefficientMul hS c := by
  classical
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [coefficientMul_ae hS (r • c) f, coefficientMul_ae hS c f,
    Lp.coeFn_smul r (coefficientMul (μ := μ) hS c f)] with x ha hb hc
  change (coefficientMul hS (r • c) f : X → ℝ) x =
    ((r • coefficientMul hS c f : Lp ℝ 2 μ) : X → ℝ) x
  rw [ha,hc]
  simp only [Pi.smul_apply,hb,smul_eq_mul,extendCoeff]
  split_ifs <;> simp [mul_assoc]

private def coefficientOperator (hS : MeasurableSet S) :
    C(S, ℝ) →L[ℝ] (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :=
  LinearMap.mkContinuous {
    toFun := coefficientMul hS
    map_add' := coefficientMul_add hS
    map_smul' := coefficientMul_smul hS } 1 (fun c => by
      change ‖coefficientMul (μ := μ) hS c‖ ≤ 1 * ‖c‖
      rw [one_mul]
      exact mulOp_bound (μ := μ) (extendCoeff c)
        (extendCoeff_meas hS c).aestronglyMeasurable (norm_nonneg c) (extendCoeff_bound c))

private def coefficientForm (hS : MeasurableSet S) :
    C(S, ℝ) →L[ℝ] (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ (Lp ℝ 2 μ) (Lp ℝ 2 μ) (Lp ℝ 2 μ →L[ℝ] ℝ)
    (innerSL ℝ)).comp (coefficientOperator hS)

private lemma coefficientForm_pair (hS : MeasurableSet S) (c : C(S, ℝ))
    (f b : Lp ℝ 2 μ) :
    Integrable (fun x => extendCoeff c x * (f x*b x)) μ ∧
    coefficientForm hS c f b = ∫ x,extendCoeff c x * (f x*b x) ∂μ := by
  refine ⟨((Lp.memLp f).integrable_mul (Lp.memLp b)).bdd_mul
    (extendCoeff_meas hS c).aestronglyMeasurable
    (ae_of_all _ (extendCoeff_bound c)),?_⟩
  exact mulOp_inner _ _ _ f b

end Coefficients

private lemma derivative_of_ftc {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {lo hi : ℝ} (hlt : lo < hi)
    (J R : Icc lo hi → Y) (hR : Continuous R)
    (hftc : ∀ (s t : Icc lo hi), J t - J s = ∫ r in (s : ℝ)..(t : ℝ), R (projIcc lo hi hlt.le r))
    (t : ℝ) (ht : t ∈ Icc lo hi) :
    HasDerivWithinAt (fun r => J (projIcc lo hi hlt.le r)) (R ⟨t,ht⟩) (Icc lo hi) t := by
  have hc := hR.comp (continuous_projIcc (h := hlt.le))
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable lo t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add
      (J ⟨lo,left_mem_Icc.mpr hlt.le⟩)
  simp only [Function.comp_apply,projIcc_of_mem hlt.le ht] at hd
  apply hd.hasDerivWithinAt.congr_of_mem _ ht
  intro r hr
  rw [projIcc_of_mem hlt.le hr]
  have he := hftc ⟨lo,left_mem_Icc.mpr hlt.le⟩ ⟨r,hr⟩
  exact (eq_add_of_sub_eq he).trans (add_comm _ _)

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- The native scalar measure uses the manifold Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- Compatibility of the Borel structure. -/
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma family_gram {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => chartGramMatrix (g p.1) α p.2 i j)
      (D.regular ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) := by
  apply chartGramMatrix_joint_contMDiffOn g D.regular
  intro p hp
  exact (hg.metricCLMSmoothAt (t := p.1) (x := p.2)
    (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt

omit [SigmaCompactSpace M] in
private lemma scalar_joint {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) :
    ContinuousOn (fun z : ℝ × M => metricScalarAt (g z.1) z.2)
      (D.regular ×ˢ (univ : Set M)) := by
  apply DifferentialGeometry.PDE.RicciFlow.scalarCont_of_joint g D.regular
    D.regular_isOpen.uniqueDiffOn
  exact family_gram hg

private def weightCurve (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {lo hi : ℝ}
    (χ : M → ℝ) (hχ : Continuous χ) (t : Icc lo hi) : C(tsupport χ, ℝ) :=
  ⟨fun x => χ x*riemannianVolumeDensity g₀ (g t) x,
    (hχ.mul (riemannianVolumeDensity_contMDiff g₀ (g t)).continuous).comp continuous_subtype_val⟩

private def rateCurve (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {lo hi : ℝ}
    (χ : M → ℝ) (hχ : Continuous χ) (t : Icc lo hi) : C(tsupport χ, ℝ) :=
  ⟨fun x => -(metricScalarAt (g t) x)*χ x*riemannianVolumeDensity g₀ (g t) x,
    (((metricScalar_smooth (g t)).continuous.neg.mul hχ).mul
      (riemannianVolumeDensity_contMDiff g₀ (g t)).continuous).comp continuous_subtype_val⟩

private lemma curves_continuous (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hKD : Icc lo hi ⊆ D.regular)
    (χ : M → ℝ) (hχ : Continuous χ) :
    Continuous (weightCurve g₀ g (lo := lo) (hi := hi) χ hχ) ∧
    Continuous (rateCurve g₀ g (lo := lo) (hi := hi) χ hχ) := by
  have hc : Continuous (fun p : Icc lo hi × tsupport χ => ((p.1 : ℝ),(p.2 : M))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have hm : ∀ p : Icc lo hi × tsupport χ,
      ((p.1 : ℝ),(p.2 : M)) ∈ D.regular ×ˢ (univ : Set M) :=
    fun p => ⟨hKD p.1.property,mem_univ _⟩
  have hρ := (riemannianVolumeDensity_family_contMDiffOn g₀ g D.regular_isOpen
    (family_gram hg)).continuousOn.comp_continuous hc hm
  have hR := (scalar_joint hg).comp_continuous hc hm
  have hχ' : Continuous (fun p : Icc lo hi × tsupport χ => χ p.2) :=
    hχ.comp (continuous_subtype_val.comp continuous_snd)
  exact ⟨ContinuousMap.continuous_of_continuous_uncurry _ (hχ'.mul hρ),
    ContinuousMap.continuous_of_continuous_uncurry _ ((hR.neg.mul hχ').mul hρ)⟩

private lemma curves_ftc (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (χ : M → ℝ) (hχ : Continuous χ) [CompactSpace (tsupport χ)]
    (s t : Icc lo hi) :
    weightCurve g₀ g χ hχ t-weightCurve g₀ g χ hχ s =
      ∫ r in (s : ℝ)..(t : ℝ),rateCurve g₀ g χ hχ (projIcc lo hi hlt.le r) := by
  have hc := (curves_continuous g₀ hg hKD χ hχ).2.comp
    (continuous_projIcc (h := hlt.le))
  ext x
  have he := (ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := volume) s t)
  change weightCurve g₀ g χ hχ t x-weightCurve g₀ g χ hχ s x =
    (ContinuousMap.evalCLM ℝ x)
      (∫ r in (s : ℝ)..(t : ℝ), rateCurve g₀ g χ hχ (projIcc lo hi hlt.le r))
  simp only [Function.comp_def] at he
  rw [← he]
  have hd (r : ℝ) (hr : r ∈ uIcc (s : ℝ) (t : ℝ)) :
      HasDerivAt (fun q => χ x*riemannianVolumeDensity g₀ (g q) x)
        (rateCurve g₀ g χ hχ (projIcc lo hi hlt.le r) x) r := by
    have hk := uIcc_subset_Icc s.property t.property hr
    have h := (hasDerivAt_riemannianVolumeDensity_of_chartGram_contMDiffOn
      g₀ D.regular_isOpen (family_gram hg) (hKD hk) (x : M)).const_mul (χ x)
    rw [PDE.RicciFlow.traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g (hpde r hk)] at h
    rw [projIcc_of_mem hlt.le hk]
    convert h using 1
    dsimp [rateCurve]
    ring
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((ContinuousMap.evalCLM ℝ x).continuous.comp hc).intervalIntegrable s t)).symm

omit [I.Boundaryless] in
private lemma physical_coefficient (g₀ h : SmoothRiemannianMetric I M)
    {χ : M → ℝ} [CompactSpace (tsupport χ)] (c : C(tsupport χ, ℝ))
    (φ : M → ℝ) (he : ∀ x, extendCoeff c x = riemannianVolumeDensity g₀ h x * φ x)
    (f b : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) :
    Integrable (fun x => φ x*f x*b x) (riemannianVolumeMeasure I M h) ∧
    coefficientForm (isClosed_tsupport χ).measurableSet c f b =
      ∫ x,φ x*f x*b x ∂riemannianVolumeMeasure I M h := by
  have hp := coefficientForm_pair (isClosed_tsupport χ).measurableSet c f b
  have hbase : Integrable (fun x => riemannianVolumeDensity g₀ h x * (φ x*f x*b x))
      (riemannianVolumeMeasure I M g₀) := by
    convert hp.1 using 1
    funext x
    rw [he]
    ring
  have hphys : Integrable (fun x => φ x*f x*b x) (riemannianVolumeMeasure I M h) := by
    rw [riemannianVolumeMeasure_eq_withDensity g₀ h]
    apply (integrable_withDensity_iff_integrable_smul'
      (μ := riemannianVolumeMeasure I M g₀)
      (f := fun x => ENNReal.ofReal (riemannianVolumeDensity g₀ h x))
      (ENNReal.measurable_ofReal.comp
        (riemannianVolumeDensity_contMDiff g₀ h).continuous.measurable)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mpr
    convert hbase using 1
    funext x
    rw [ENNReal.toReal_ofReal (le_of_lt (riemannianVolumeDensity_pos g₀ h x)),smul_eq_mul]
  refine ⟨hphys,?_⟩
  rw [hp.2,integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul g₀ h]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by dsimp only; rw [he]; simp only [smul_eq_mul]; ring)

omit [I.Boundaryless] in
private lemma weight_physical (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {lo hi : ℝ}
    (χ : M → ℝ) (hχ : Continuous χ) [CompactSpace (tsupport χ)]
    (t : Icc lo hi) (f b : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) :
    Integrable (fun x => χ x*f x*b x) (riemannianVolumeMeasure I M (g t)) ∧
    coefficientForm (isClosed_tsupport χ).measurableSet (weightCurve g₀ g χ hχ t) f b =
      ∫ x,χ x*f x*b x ∂riemannianVolumeMeasure I M (g t) := by
  apply physical_coefficient
  intro x
  classical
  dsimp [extendCoeff,weightCurve]
  split_ifs with hx
  · ring
  · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]

omit [I.Boundaryless] in
private lemma rate_physical (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {lo hi : ℝ}
    (χ : M → ℝ) (hχ : Continuous χ) [CompactSpace (tsupport χ)]
    (t : Icc lo hi) (f b : Lp ℝ 2 (riemannianVolumeMeasure I M g₀)) :
    Integrable (fun x => metricScalarAt (g t) x*χ x*f x*b x)
      (riemannianVolumeMeasure I M (g t)) ∧
    coefficientForm (isClosed_tsupport χ).measurableSet (rateCurve g₀ g χ hχ t) f b =
      -(∫ x,metricScalarAt (g t) x*χ x*f x*b x ∂riemannianVolumeMeasure I M (g t)) := by
  have hp := physical_coefficient g₀ (g t) (rateCurve g₀ g χ hχ t)
    (fun x => -(metricScalarAt (g t) x)*χ x) (fun x => by
      classical
      dsimp [extendCoeff,rateCurve]
      split_ifs with hx
      · ring
      · rw [image_eq_zero_of_notMem_tsupport hx,mul_zero,mul_zero]) f b
  have he : (fun x => -(metricScalarAt (g t) x)*χ x*f x*b x) =
      fun x => -(metricScalarAt (g t) x*χ x*f x*b x) := by funext x; ring
  rw [he] at hp
  exact ⟨integrable_neg_iff.mp hp.1,hp.2.trans (integral_neg _)⟩

/-- A compact smooth spatial coefficient gives an actual operator-norm derivative of
moving physical scalar mass, with negative scalar-curvature rate and oriented endpoint FTC. -/
theorem scalarMetricCompactMassDerivative
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (_hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχc : HasCompactSupport χ) :
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let K := Icc lo hi
  let pt := projIcc lo hi hlt.le
  let μ := fun t : K => riemannianVolumeMeasure I M (g t)
  ∃ (N : ℝ) (J R : K → L →L[ℝ] L →L[ℝ] ℝ), 0 ≤ N ∧
    (∀ (t : K) (f b : L),
      Integrable (fun x => χ x*f x*b x) (μ t) ∧
      Integrable (fun x => metricScalarAt (g t) x*χ x*f x*b x) (μ t) ∧
      J t f b = ∫ x,χ x*f x*b x ∂μ t ∧
      R t f b = -(∫ x,metricScalarAt (g t) x*χ x*f x*b x ∂μ t) ∧
      J t f b = J t b f ∧ R t f b = R t b f) ∧
    (∀ t : K, ‖J t‖ ≤ N ∧ ‖R t‖ ≤ N) ∧
    Continuous J ∧ Continuous R ∧
    (∀ (t : ℝ) (ht : t ∈ K), HasDerivWithinAt (fun r => J (pt r)) (R ⟨t,ht⟩) K t) ∧
    (∀ (s t : K),
      J t - J s = ∫ r in (s : ℝ)..(t : ℝ),R (pt r)) ∧
    (∀ (s t : K), ‖J t - J s‖ ≤ N*|(t : ℝ)-(s : ℝ)|) ∧
    (∀ (f b : L) (t : ℝ) (_ht : t ∈ K),
      HasDerivWithinAt
        (fun r => ∫ x,χ x*f x*b x ∂riemannianVolumeMeasure I M (g (pt r)))
        (-(∫ x,metricScalarAt (g t) x*χ x*f x*b x
          ∂riemannianVolumeMeasure I M (g t))) K t) ∧
    (∀ (f b : L) (s t : K),
      (∫ x,χ x*f x*b x ∂μ t)-(∫ x,χ x*f x*b x ∂μ s) =
        -(∫ r in (s : ℝ)..(t : ℝ),
          ∫ x,metricScalarAt (g (pt r)) x*χ x*f x*b x
            ∂riemannianVolumeMeasure I M (g (pt r)))) := by
  dsimp only
  let : CompactSpace (tsupport χ) := isCompact_iff_compactSpace.mp hχc
  let K := Icc lo hi
  let L := Lp ℝ 2 (riemannianVolumeMeasure I M g₀)
  let pt := projIcc lo hi hlt.le
  let Φ := coefficientForm (μ := riemannianVolumeMeasure I M g₀) (isClosed_tsupport χ).measurableSet
  let w := weightCurve g₀ g (lo := lo) (hi := hi) χ hχ.continuous
  let v := rateCurve g₀ g (lo := lo) (hi := hi) χ hχ.continuous
  let J : K → L →L[ℝ] L →L[ℝ] ℝ := fun t => Φ (w t)
  let R : K → L →L[ℝ] L →L[ℝ] ℝ := fun t => Φ (v t)
  have hc := curves_continuous g₀ hg hKD χ hχ.continuous
  have hJ : Continuous J := Φ.continuous.comp hc.1
  have hR : Continuous R := Φ.continuous.comp hc.2
  have hftc (s t : K) : J t - J s = ∫ r in (s : ℝ)..(t : ℝ),R (pt r) := by
    calc
      J t - J s = Φ (w t-w s) := (map_sub Φ _ _).symm
      _ = Φ (∫ r in (s : ℝ)..(t : ℝ),v (pt r)) :=
        congrArg Φ (curves_ftc g₀ hg hlt hKD hpde χ hχ.continuous s t)
      _ = ∫ r in (s : ℝ)..(t : ℝ),R (pt r) :=
        (Φ.intervalIntegral_comp_comm ((hc.2.comp continuous_projIcc).intervalIntegrable s t)).symm
  have hd := derivative_of_ftc hlt J R hR hftc
  obtain ⟨NJ,hNJ⟩ := isCompact_univ.exists_bound_of_continuousOn hJ.continuousOn
  obtain ⟨NR,hNR⟩ := isCompact_univ.exists_bound_of_continuousOn hR.continuousOn
  let N := max 0 (max NJ NR)
  have hN : 0 ≤ N := le_max_left _ _
  have hNb (t : K) : ‖J t‖ ≤ N ∧ ‖R t‖ ≤ N :=
    ⟨(hNJ t (mem_univ _)).trans ((le_max_left NJ NR).trans (le_max_right _ _)),
      (hNR t (mem_univ _)).trans ((le_max_right NJ NR).trans (le_max_right _ _))⟩
  refine ⟨N,J,R,hN,?_,hNb,hJ,hR,hd,hftc,?_,?_,?_⟩
  · intro t f b
    have hj := weight_physical g₀ g χ hχ.continuous t f b
    have hr := rate_physical g₀ g χ hχ.continuous t f b
    refine ⟨hj.1,hr.1,hj.2,hr.2,?_,?_⟩
    · rw [hj.2,(weight_physical g₀ g χ hχ.continuous t b f).2]
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by dsimp only; ring)
    · rw [hr.2,(rate_physical g₀ g χ hχ.continuous t b f).2]
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by dsimp only; ring)
  · intro s t
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => J (pt r)) (f' := fun r => R (pt r)) (C := N)
      (fun r hr => by rw [show pt r = ⟨r,hr⟩ from projIcc_of_mem hlt.le hr]; exact hd r hr)
      (fun r _ => (hNb (pt r)).2) (convex_Icc lo hi) s.property t.property
    simpa only [pt,projIcc_of_mem hlt.le s.property,projIcc_of_mem hlt.le t.property,
      Real.norm_eq_abs] using hh
  · intro f b t ht
    let ev : (L →L[ℝ] L →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ b).comp (ContinuousLinearMap.apply ℝ (L →L[ℝ] ℝ) f)
    have hh := ev.hasFDerivAt.comp_hasDerivWithinAt t (hd t ht)
    change HasDerivWithinAt (fun r => J (pt r) f b) (R ⟨t,ht⟩ f b) K t at hh
    convert hh using 1
    · funext r
      exact (weight_physical g₀ g χ hχ.continuous (pt r) f b).2.symm
    · exact (rate_physical g₀ g χ hχ.continuous ⟨t,ht⟩ f b).2.symm
  · intro f b s t
    let ev : (L →L[ℝ] L →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ b).comp (ContinuousLinearMap.apply ℝ (L →L[ℝ] ℝ) f)
    have hh := congrArg ev (hftc s t)
    have hiEv := ev.intervalIntegral_comp_comm (μ := volume)
      ((hR.comp (continuous_projIcc (h := hlt.le))).intervalIntegrable s t)
    simp only [Function.comp_def] at hiEv
    rw [← hiEv] at hh
    change J t f b-J s f b = ∫ r in (s : ℝ)..(t : ℝ),R (pt r) f b at hh
    rw [(weight_physical g₀ g χ hχ.continuous t f b).2,
      (weight_physical g₀ g χ hχ.continuous s f b).2] at hh
    rw [hh,← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro r _
    exact (rate_physical g₀ g χ hχ.continuous (pt r) f b).2

end Geometry
end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
