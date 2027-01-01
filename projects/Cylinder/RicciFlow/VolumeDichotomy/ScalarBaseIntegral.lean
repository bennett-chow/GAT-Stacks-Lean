import RicciFlow.VolumeDichotomy.ScalarBaseDensity
import RicciFlow.VolumeDichotomy.ScalarBasePolynomial
import RicciFlow.VolumeDichotomy.ScalarBaseError

/-! # Scalar-base integral from geometric polynomial bounds -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Polynomial bounds only on the actual integration region suffice for the
scalar-base estimate. No integrability of a density or core error is assumed. -/
theorem scalar_base_integral_of_polynomial_bounds
    (g : SmoothRiemannianMetric I M) (f ξ : C^∞⟮I, M; ℝ⟯) (h : ℝ → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hS0 : ∀ x, 0 ≤ metricScalarAt g x)
    (hSf : ∀ x, metricScalarAt g x ≤ f x)
    (hproper : Tendsto (f : M → ℝ) (cocompact M) atTop)
    (hξ : ∀ x, ξ x = scalarTailCutoff (metricScalarAt g x / Real.sqrt (1 + f x)))
    (hBc : ∀ T : ℝ, Continuous (scalarWeightDensity g f h T))
    {C p : ℝ} (hC : 0 < C) (hp : p ≤ 1)
    (hpoly : ∀ x, metricScalarAt g x ≤ 2 * Real.sqrt (1 + f x) ∨
      metricScalarAt g x ≤ 4 → ∀ T : ℝ, 4 ≤ T →
      |scalarWeightDensity g f h T x| ≤ C * (1 + f x)^4)
    (hmom : ∀ T : ℝ, 1 ≤ T →
      Integrable (fun x => (1 + f x)^4 * gaussianWeight (f : M → ℝ) T x)
        (riemannianVolumeMeasure I M g) ∧
      Integrable (fun x => (1 + f x) * gaussianWeight (f : M → ℝ) T x)
        (riemannianVolumeMeasure I M g))
    (hsign : ∃ A : ℝ, ∀ x, A ≤ f x → 4 < metricScalarAt g x → 0 < ξ x →
      ∀ T : ℝ, 4 ≤ T → scalarWeightDensity g f h T x ≤ 0)
    (herr : ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 1 ≤ T →
      Integrable (fun x => scalarBaseCutoffError g f ξ h x * gaussianWeight (f : M → ℝ) T x)
        (riemannianVolumeMeasure I M g) ∧
      (∫ x, |scalarBaseCutoffError g f ξ h x| * gaussianWeight (f : M → ℝ) T x
        ∂riemannianVolumeMeasure I M g) ≤ D * T ^ (1 - p / 4)) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 4 ≤ T →
      Integrable (fun x => scalarBaseDensity g f ξ h T x * gaussianWeight (f : M → ℝ) T x)
        (riemannianVolumeMeasure I M g) ∧
      IntegrableOn (fun x => scalarWeightDensity g f h T x * gaussianWeight (f : M → ℝ) T x)
        {x | metricScalarAt g x ≤ 4} (riemannianVolumeMeasure I M g) ∧
      (∫ x, scalarBaseDensity g f ξ h T x * gaussianWeight (f : M → ℝ) T x
        ∂riemannianVolumeMeasure I M g) ≤
      (∫ x in {x | metricScalarAt g x ≤ 4}, scalarWeightDensity g f h T x *
        gaussianWeight (f : M → ℝ) T x ∂riemannianVolumeMeasure I M g) +
        D * T ^ (1 - p / 4) := by
  let μ := riemannianVolumeMeasure I M g
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  let S := metricScalarAt g
  have hf := f.contMDiff.continuous
  have hs := (metricScalar_smooth g).continuous
  have hξ01 (x : M) : 0 ≤ ξ x ∧ ξ x ≤ 1 := by rw [hξ]; exact scalarTailCutoff_mem _
  have hsupport (x : M) (hx : ξ x ≠ 0) : S x ≤ 2 * Real.sqrt (1 + f x) := by
    by_contra! hh
    have hr : 0 < Real.sqrt (1 + f x) := Real.sqrt_pos.mpr (by linarith [hf0 x])
    have heq := scalarTailCutoff_zero (z := S x / Real.sqrt (1 + f x))
      ((le_div_iff₀ hr).mpr hh.le)
    exact hx ((hξ x).trans heq)
  obtain ⟨A, hsign⟩ := hsign
  obtain ⟨K, hK, hout⟩ := mem_cocompact.mp (hproper.eventually_gt_atTop (max A 15))
  let G := fun x => 2 * C * (1 + f x)^4 + (1 + f x)
  have hGc : Continuous G := by dsimp [G]; fun_prop
  have hGi : Integrable (K.indicator G) μ :=
    hGc.continuousOn.integrableOn_compact hK |>.integrable_indicator hK.measurableSet
  let L := ∫ x, |K.indicator G x| ∂μ
  obtain ⟨D, hD, herr⟩ := herr
  refine ⟨D + |L| + 1, by positivity, ?_⟩
  intro T hT
  let w := gaussianWeight (f : M → ℝ) T
  let B := scalarWeightDensity g f h T
  have hw (x : M) : 0 ≤ w x := (Real.exp_pos _).le
  have hwc : Continuous w := Real.continuous_exp.comp (hf.neg.div_const T)
  have h1 : 1 ≤ T := by linarith
  obtain ⟨hm4, hm1⟩ := hmom T h1
  have hb (x : M) : |ξ x * B x| ≤ C * (1 + f x)^4 := by
    by_cases hx : ξ x = 0
    · rw [hx, zero_mul, abs_zero]; positivity
    · rw [abs_mul, abs_of_nonneg (hξ01 x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hξ01 x).2).trans
        (hpoly x (Or.inl (hsupport x hx)) T hT)
  have hconst (x : M) : |(1 - ξ x) * (1 - S x)| ≤ 1 + f x := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hξ01 x).2)]
    have hb' : |1 - S x| ≤ 1 + f x := abs_le.mpr
      ⟨by dsimp [S]; linarith [hSf x, hf0 x], by dsimp [S]; linarith [hS0 x, hf0 x]⟩
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hξ01 x).1])).trans hb'
  have hiB : Integrable (fun x => ξ x * B x * w x) μ := (hm4.const_mul C).mono'
    (((ξ.contMDiff.continuous.mul (hBc T)).mul hwc).measurable.aestronglyMeasurable)
    (ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw x), mul_assoc] using
        mul_le_mul_of_nonneg_right (hb x) (hw x))
  have hiConst : Integrable (fun x => (1 - ξ x) * (1 - S x) * w x) μ := hm1.mono'
    ((((continuous_const.sub ξ.contMDiff.continuous).mul
      (continuous_const.sub hs)).mul hwc).measurable.aestronglyMeasurable)
    (ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw x)] using
        mul_le_mul_of_nonneg_right (hconst x) (hw x))
  have hiLow : IntegrableOn (fun x => B x * w x) {x | S x ≤ 4} μ := by
    have hlowm : MeasurableSet {x | S x ≤ 4} := measurableSet_le hs.measurable measurable_const
    have hlo : Integrable ({x | S x ≤ 4}.indicator (fun x => B x * w x)) μ :=
      (hm4.const_mul C).mono'
        ((((hBc T).mul hwc).measurable.indicator hlowm).aestronglyMeasurable)
        (ae_of_all _ fun x => by
          by_cases hx : x ∈ {x | S x ≤ 4}
          · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw x)]
            exact (mul_le_mul_of_nonneg_right (hpoly x (Or.inr hx) T hT) (hw x)).trans_eq
              (by ring)
          · rw [indicator_of_notMem hx, norm_zero]
            exact mul_nonneg hC.le (mul_nonneg (pow_nonneg (by linarith [hf0 x]) 4) (hw x)))
    exact (integrable_indicator_iff hlowm).mp hlo
  obtain ⟨hiG, hGiB⟩ := gaussian_integrable_core_bound μ (f : M → ℝ)
    (K.indicator G) hf.measurable hf0 hGi (show 0 < T by linarith)
  have hGcB : (∫ x, K.indicator G x * w x ∂μ) ≤ L := by
    calc
      _ ≤ ∫ x, |K.indicator G x| * w x ∂μ := integral_mono hiG
        (by change Integrable (fun x => |K.indicator G x| * gaussianWeight (f : M → ℝ) T x) μ
            have habs (x : M) : |gaussianWeight (f : M → ℝ) T x| = gaussianWeight (f : M → ℝ) T x :=
              abs_of_nonneg (hw x)
            simpa only [abs_mul, habs] using hiG.abs)
        (fun x => mul_le_mul_of_nonneg_right (le_abs_self _) (hw x))
      _ ≤ L := hGiB
  obtain ⟨hiE, hEiB⟩ := herr T h1
  have hcore (x : M) (_ : x ∈ K) :
      ξ x * B x + (1 - ξ x) * (1 - S x) ≤ (if S x ≤ 4 then B x else 0) + G x := by
    have hxiB := (le_abs_self (ξ x * B x)).trans (hb x)
    have hc := (le_abs_self ((1 - ξ x) * (1 - S x))).trans (hconst x)
    by_cases hx : S x ≤ 4
    · rw [ite_eq_left hx]
      have hBl := (neg_abs_le (B x)).trans' (neg_le_neg (hpoly x (Or.inr hx) T hT))
      dsimp [G]; linarith
    · rw [ite_eq_right hx]
      dsimp [G]; nlinarith [pow_nonneg (show 0 ≤ 1 + f x by linarith [hf0 x]) 4]
  have hext (x : M) (hx : x ∉ K) : 0 ≤ ξ x ∧ ξ x ≤ 1 ∧
      (S x ≤ 4 → ξ x = 1) ∧ (4 < S x → ξ x * B x ≤ 0) := by
    have hxA : A ≤ f x := (le_max_left A 15).trans (hout hx).le
    have hx15 : 15 ≤ f x := (le_max_right A 15).trans (hout hx).le
    refine ⟨(hξ01 x).1, (hξ01 x).2, ?_, ?_⟩
    · intro hxS
      rw [hξ]
      apply scalarTailCutoff_one
      apply (div_le_one (Real.sqrt_pos.mpr (by linarith [hf0 x]))).mpr
      exact hxS.trans (Real.le_sqrt_of_sq_le (by linarith))
    · intro hxS
      by_cases hz : ξ x = 0
      · simp only [hz, zero_mul, le_refl]
      · exact mul_nonpos_of_nonneg_of_nonpos (hξ01 x).1
          (hsign x hxA hxS (lt_of_le_of_ne (hξ01 x).1 (Ne.symm hz)) T hT)
  obtain ⟨hi, hbound⟩ := integral_scalar_base_density_le μ S ξ B
    (scalarBaseCutoffError g f ξ h) w G K hs.measurable hw hiB hiConst hiE hiLow hiG hcore hext
  refine ⟨hi, hiLow, ?_⟩
  have hpow : 1 ≤ T ^ (1 - p / 4) := Real.one_le_rpow h1 (by linarith)
  have hLmul := mul_le_mul_of_nonneg_left hpow (abs_nonneg L)
  change (∫ x, (ξ x * B x + (1 - ξ x) * (1 - S x) + scalarBaseCutoffError g f ξ h x) * w x ∂μ) ≤
    (∫ x in {x | S x ≤ 4}, B x * w x ∂μ) + (D + |L| + 1) * T ^ (1 - p / 4)
  change (∫ x, |scalarBaseCutoffError g f ξ h x| * w x ∂μ) ≤ D * T ^ (1 - p / 4) at hEiB
  have hL := hGcB.trans (le_abs_self L)
  nlinarith
section ZeroAVR
variable [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

/-- The actual density estimate, with Gaussian integrability and compact
corrections derived from Li–Wang moments and the geometric ratio bounds. -/
theorem scalar_base_integral_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hLW : LiWangMomentStatement g f) {m p C : ℝ} (hm : 0 < m)
    (hlower : ∀ x, m ≤ metricScalarAt g x) (hp : 0 < p) (hp1 : p < 1) (hC : 0 ≤ C)
    (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (htail : ∀ s ≥ 3, h s = C * s ^ (-p))
    (ξ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hξ : ∀ x, ξ x = scalarTailCutoff (metricScalarAt g x / Real.sqrt (1 + f x)))
    {A : ℝ}
    (hq : ∀ x, metricScalarAt g x ≤ 2 * Real.sqrt (1 + f x) ∨ metricScalarAt g x ≤ 4 →
      |scalarLaplacianRatio g x| ≤ A ∧ |scalarGradientRatio g x| ≤ A ∧ |scalarRicciRatio g x| ≤ A)
    (hsign : ∃ F : ℝ, ∀ x, F ≤ f x → 4 < metricScalarAt g x → 0 < ξ x →
      ∀ T : ℝ, 4 ≤ T → scalarWeightDensity g f h T x ≤ 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 4 ≤ T →
      Integrable (fun x => scalarBaseDensity g f ξ h T x * gaussianWeight (f : M → ℝ) T x)
        (riemannianVolumeMeasure 𝓘(ℝ, E) M g) ∧
      IntegrableOn (fun x => scalarWeightDensity g f h T x * gaussianWeight (f : M → ℝ) T x)
        {x | metricScalarAt g x ≤ 4} (riemannianVolumeMeasure 𝓘(ℝ, E) M g) ∧
      (∫ x, scalarBaseDensity g f ξ h T x * gaussianWeight (f : M → ℝ) T x
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) ≤
      (∫ x in {x | metricScalarAt g x ≤ 4}, scalarWeightDensity g f h T x *
        gaussianWeight (f : M → ℝ) T x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g) +
        D * T ^ (1 - p / 4) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hpos (x : M) : 0 < metricScalarAt g x := hm.trans_le (hlower x)
  obtain ⟨J, _, hjet⟩ := bounded_scalar_multiplier_jets hh hp.le htail
  obtain ⟨K, hK, hpoly⟩ := scalarWeightDensity_polynomial_bound hn hjet hpos hq
  have hf0 (x : M) : 0 ≤ f x := by
    have hn' := hn.2.2 x
    linarith [normGradSqFun_nonneg g f x, (hpos x).le]
  have hsf (x : M) : metricScalarAt g x ≤ f x := by
    linarith [hn.2.2 x, normGradSqFun_nonneg g f x]
  apply scalar_base_integral_of_polynomial_bounds g f ξ h hf0 (fun x => (hpos x).le)
    hsf (normalizedGradientRicciSoliton_potential_tendsto_cocompact_atTop hn) hξ
    (continuous_scalarWeightDensity hn hh) hK hp1.le hpoly
  · intro T hT
    refine ⟨integrable_potential_pow_gaussian_of_liWangMoment hn hLW hm hlower 4 hT, ?_⟩
    simpa only [pow_one] using
      integrable_potential_pow_gaussian_of_liWangMoment hn hLW hm hlower 1 hT
  · exact hsign
  · exact integrated_scalar_base_cutoff_error_of_zero_avr hn hdim hzero κ hcompare hreg
      hexclude hLW hm hlower hp hp1 hC h hh htail ξ hξ
end ZeroAVR
end RicciFlow.VolumeDichotomy
