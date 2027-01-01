/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NativeScalarChartGreen
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-! # Native scalar spacetime equation in actual chart coordinates -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology InnerProductSpace ENNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Literal physical-volume testing of the given native trajectories. -/
def nativeScalarSpacetimeTesting (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {T : ℝ} (hT : 0 < T)
    (v : timeL2 (TensorH1Compl q 0 0) T)
    (f : timeL2 (Lp ℝ 2 (riemannianVolumeMeasure I M q)) T) : Prop :=
  let pt := projIcc 0 T hT.le
  ∀ φ : ℝ × M → ℝ, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
    (∀ x, φ (0, x) = 0) → (∀ x, φ (T, x) = 0) →
    let R := fun r : ℝ =>
      (∫ x, scalarH1ToL2 q (v r) x * deriv (fun s => φ (s, x)) (pt r)
        ∂riemannianVolumeMeasure I M (g (pt r))) +
      (∫ x, scalarH1ToL2 q (v r) x *
        laplacian (Geometry.Connection.LeviCivita (g (pt r))) (g (pt r))
          (fun y => φ (pt r, y)) x ∂riemannianVolumeMeasure I M (g (pt r))) +
      (∫ x, f r x * φ (pt r, x) ∂riemannianVolumeMeasure I M (g (pt r)))
    IntervalIntegrable R volume 0 T ∧ ∫ r in (0 : ℝ)..T, R r = 0

/-- Actual product representatives, weak partials, bounds and weighted chart equation. -/
def nativeScalarChartSpacetimeContract (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {T : ℝ} (hT : 0 < T) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) : Prop :=
  let ν := timeMeasure T
  let μO := (volume : Measure Eucl).restrict O
  let μ := ν.prod μO
  let R := chartRestrictionLp q α hO.measurableSet hOc hOs 2
  let Q := R.comp (scalarH1ToL2 q)
  let P := fun i => scalarChartPartial q α hO hOc hOs i
  let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2
  let A := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g p.1) α i j p.2
  ∃ N : ℝ, 1 ≤ N ∧
    ∀ (v : timeL2 (TensorH1Compl q 0 0) T)
      (f : timeL2 (Lp ℝ 2 (riemannianVolumeMeasure I M q)) T),
      let U := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Q.compLpL 2 ν v)
      let DU := fun i => Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        ((P i).compLpL 2 ν v)
      let F := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (R.compLpL 2 ν f)
      (‖U‖ ^ 2 + (∑ i, ‖DU i‖ ^ 2) + ‖F‖ ^ 2 ≤ N * (‖v‖ ^ 2 + ‖f‖ ^ 2)) ∧
      (∀ᵐ t ∂ν, (fun y => U (t, y)) =ᵐ[μO] fun y => scalarH1ToL2 q (v t) (κ y)) ∧
      (∀ᵐ t ∂ν, (fun y => F (t, y)) =ᵐ[μO] fun y => f t (κ y)) ∧
      (∀ i, ∀ᵐ t ∂ν, (fun y => DU i (t, y)) =ᵐ[μO] (P i (v t) : Eucl → ℝ)) ∧
      (∀ᵐ t ∂ν, ∀ i, _root_.DeGiorgi.HasWeakPartialDeriv i
        (fun y => DU i (t, y)) (fun y => U (t, y)) O) ∧
      (nativeScalarSpacetimeTesting q g hT v f →
        ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo (0 : ℝ) T ×ˢ O →
          let TimeTerm := fun p => ρ p * U p * fderiv ℝ φ p (1, 0)
          let SourceTerm := fun p => ρ p * F p * φ p
          let FluxTerm := fun p => ∑ i, ∑ j, A i j p * DU i p *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1)
          Integrable TimeTerm μ ∧ Integrable SourceTerm μ ∧ Integrable FluxTerm μ ∧
          (∫ p, TimeTerm p ∂μ) = (∫ p, FluxTerm p ∂μ) - ∫ p, SourceTerm p ∂μ)

open private uncurry_clm_norm chart_product_slices chart_source_slices
  product_test_integrabilities product_test_equation spatial_fderiv_eq
  chart_density_smooth chart_weighted_smooth integral_chartPullback from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryChartEquation

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma chart_time_derivative (α : M) {φ : ℝ × Eucl → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (t : ℝ) (x : M) :
    deriv (fun s => Chart.chartPullback I α (fun y => φ (s, y)) x) t =
      Chart.chartPullback I α (fun y => fderiv ℝ φ (t, y) (1, 0)) x := by
  apply HasDerivAt.deriv
  by_cases hx : x ∈ (chartAt H α).source
  · simp_rw [Chart.chartPullback_apply_of_mem (I := I) α _ hx]
    exact (hφ.differentiable (by simp) (t, toEuclidean (extChartAt I α x))).hasFDerivAt
      |>.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (toEuclidean (extChartAt I α x))))
  · simp_rw [Chart.chartPullback_apply_of_notMem (I := I) α _ hx]
    exact hasDerivAt_const t 0

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma chart_time_zero (α : M) {φ : ℝ × Eucl → ℝ} {t : ℝ}
    (hφ : ∀ y, φ (t, y) = 0) (x : M) :
    Chart.chartPullback I α (fun y => φ (t, y)) x = 0 := by
  by_cases hx : x ∈ (chartAt H α).source
  · rw [Chart.chartPullback_apply_of_mem (I := I) α _ hx]
    exact hφ _
  · exact Chart.chartPullback_apply_of_notMem (I := I) α _ hx

private lemma scalar_laplacian_chart (q h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q h C) (α : M)
    {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (v : TensorH1Compl q 0 0) (φ : Eucl → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ O) :
    (∫ x, scalarH1ToL2 q v x *
      laplacian (Geometry.Connection.LeviCivita h) h (Chart.chartPullback I α φ) x
      ∂riemannianVolumeMeasure I M h) =
      -(∫ y in O, ∑ i, ∑ j, weightedInvGramOnEuclid h α i j y *
        scalarChartPartial q α hO hOc hOs i v y *
          fderiv ℝ φ y (EuclideanSpace.single j 1)) := by
  obtain ⟨hψ, _hcψ, hΔ, _hsψ, hgreen⟩ :=
    native_scalar_chart_green q h hb α hO hOc hOs φ hφ hφc hφs
  have hp : (∫ x, scalarH1ToL2 q v x *
      laplacian (Geometry.Connection.LeviCivita h) h (Chart.chartPullback I α φ) x
      ∂riemannianVolumeMeasure I M h) =
      ⟪scalarH1ToL2 h (scalarH1MetricEquiv q h hb v),
        hΔ.toLp (ΔG h ⟨Chart.chartPullback I α φ, hψ⟩)⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(scalarH1MetricEquiv_ae q h hb v).2, hΔ.coeFn_toLp] with x hx hdx
    rw [hx, hdx, Real.inner_apply]
    exact congrArg (fun z : ℝ => scalarH1ToL2 q v x * z) (laplacian_levi_eq h hψ x)
  exact hp.trans (hgreen v).2

private lemma physical_chart_spacetime (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {T C : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (v : timeL2 (TensorH1Compl q 0 0) T)
    (f : timeL2 (Lp ℝ 2 (riemannianVolumeMeasure I M q)) T)
    (hw : nativeScalarSpacetimeTesting q g hT v f)
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (φ : ℝ × Eucl → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo (0 : ℝ) T ×ˢ O) :
    let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
    (∫ r in Icc (0 : ℝ) T,
      (∫ y in O, densityOnEuclid (g r) α y * scalarH1ToL2 q (v r) (κ y) *
        fderiv ℝ φ (r, y) (1, 0)) +
      (∫ y in O, densityOnEuclid (g r) α y * f r (κ y) * φ (r, y)) -
      (∫ y in O, ∑ i, ∑ j, weightedInvGramOnEuclid (g r) α i j y *
        scalarChartPartial q α hO hOc hOs i (v r) y *
        fderiv ℝ (fun z => φ (r, z)) y (EuclideanSpace.single j 1))) = 0 := by
  intro κ
  let fp := fun p : ℝ × M => Chart.chartPullback I α (fun y => φ (p.1, y)) p.2
  let φ' := fun p : ℝ × Eucl => fderiv ℝ φ p (1, 0)
  have hφ' : ContDiff ℝ ∞ φ' :=
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hφ'c : HasCompactSupport φ' := hφc.fderiv_apply ℝ (1, 0)
  have ht : tsupport φ ⊆ (univ : Set ℝ) ×ˢ Chart.chartTargetEuclid (I := I) α :=
    hφs.trans (prod_mono (subset_univ _) (subset_closure.trans hOs))
  have hfp : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ fp :=
    Chart.chartPullback_contMDiff_prod_of_hasCompactSupport (I := I) α hφ hφc ht
  have hfpc : HasCompactSupport fp :=
    Chart.hasCompactSupport_chartPullback_prod (I := I) (φ := φ) α hφc ht
  have hfp0 (x : M) : fp (0, x) = 0 :=
    chart_time_zero α (fun y => image_eq_zero_of_notMem_tsupport
      (f := φ) (fun h => (lt_irrefl (0 : ℝ)) (hφs h).1.1)) x
  have hfpT (x : M) : fp (T, x) = 0 :=
    chart_time_zero α (fun y => image_eq_zero_of_notMem_tsupport
      (f := φ) (fun h => (lt_irrefl T) (hφs h).1.2)) x
  have hphys := hw fp hfp hfpc hfp0 hfpT
  let pt := projIcc 0 T hT.le
  let RR := fun r : ℝ =>
    (∫ x, scalarH1ToL2 q (v r) x * deriv (fun s => fp (s, x)) (pt r)
      ∂riemannianVolumeMeasure I M (g (pt r))) +
    (∫ x, scalarH1ToL2 q (v r) x *
      laplacian (Geometry.Connection.LeviCivita (g (pt r))) (g (pt r))
        (fun y => fp (pt r, y)) x ∂riemannianVolumeMeasure I M (g (pt r))) +
    (∫ x, f r x * fp (pt r, x) ∂riemannianVolumeMeasure I M (g (pt r)))
  have hz : ∫ r in (0 : ℝ)..T, RR r = 0 := hphys.2
  have hslice (r : ℝ) : tsupport (fun y => φ (r, y)) ⊆ O := by
    intro y hy
    exact (hφs (tsupport_comp_subset_preimage φ
      (continuous_const.prodMk continuous_id) hy)).2
  have hslice' (r : ℝ) : tsupport (fun y => φ' (r, y)) ⊆ O := by
    intro y hy
    have hh := tsupport_comp_subset_preimage φ'
      (continuous_const.prodMk continuous_id) hy
    exact (hφs (tsupport_fderiv_apply_subset ℝ (1, 0) hh)).2
  have he : RR =ᵐ[volume.restrict (Icc (0 : ℝ) T)] fun r =>
      (∫ y in O, densityOnEuclid (g r) α y * scalarH1ToL2 q (v r) (κ y) *
        fderiv ℝ φ (r, y) (1, 0)) +
      (∫ y in O, densityOnEuclid (g r) α y * f r (κ y) * φ (r, y)) -
      (∫ y in O, ∑ i, ∑ j, weightedInvGramOnEuclid (g r) α i j y *
        scalarChartPartial q α hO hOc hOs i (v r) y *
        fderiv ℝ (fun z => φ (r, z)) y (EuclideanSpace.single j 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have hpt : (pt r : ℝ) = r := congrArg Subtype.val (projIcc_of_mem hT.le hr)
    simp only [RR, hpt, fp]
    simp_rw [chart_time_derivative α hφ]
    have htime := integral_chartPullback (g r) α (ψ := fun y => φ' (r, y))
      (Lp.stronglyMeasurable (scalarH1ToL2 q (v r))).measurable
      ((hφ'.continuous.comp (continuous_const.prodMk continuous_id)).measurable)
      (hφ'c.comp_prodMk_right r) (subset_closure.trans hOs) (hslice' r)
    have hsource := integral_chartPullback (g r) α (ψ := fun y => φ (r, y))
      (Lp.stronglyMeasurable (f r)).measurable
      ((hφ.continuous.comp (continuous_const.prodMk continuous_id)).measurable)
      (hφc.comp_prodMk_right r) (subset_closure.trans hOs) (hslice r)
    have hlap := scalar_laplacian_chart q (g r) (hb r hr) α hO hOc hOs (v r)
      (fun y => φ (r, y)) (hφ.comp (contDiff_const.prodMk contDiff_id))
      (hφc.comp_prodMk_right r) (hslice r)
    rw [htime, hlap, hsource]
    ring
  calc
    _ = ∫ r in Icc (0 : ℝ) T, RR r := (integral_congr_ae he).symm
    _ = ∫ r in (0 : ℝ)..T, RR r := by
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hT.le]
    _ = 0 := hz

/-- Literal physical testing yields the weighted weak PDE in the original chart. -/
theorem native_scalar_chart_spacetime (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval)
    (hg : MetricFamilySmoothOn D g) {T C : ℝ} (hT : 0 < T)
    (hKD : Icc (0 : ℝ) T ⊆ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    nativeScalarChartSpacetimeContract q g hT α hO hOc hOs := by
  classical
  unfold nativeScalarChartSpacetimeContract
  intro ν μO μ R Q P κ ρ A
  let N := 1 + ‖Q‖ ^ 2 + (∑ i, ‖P i‖ ^ 2) + ‖R‖ ^ 2
  have hsum : 0 ≤ ∑ i, ‖P i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hN : 1 ≤ N := by
    dsimp only [N]
    linarith only [sq_nonneg ‖Q‖, sq_nonneg ‖R‖, hsum]
  refine ⟨N, hN, ?_⟩
  intro v f U DU F
  have hUn : ‖U‖ ^ 2 ≤ ‖Q‖ ^ 2 * ‖v‖ ^ 2 := by
    simpa only [mul_pow] using
      pow_le_pow_left₀ (norm_nonneg U) (uncurry_clm_norm Q v) 2
  have hFn : ‖F‖ ^ 2 ≤ ‖R‖ ^ 2 * ‖f‖ ^ 2 := by
    simpa only [mul_pow] using
      pow_le_pow_left₀ (norm_nonneg F) (uncurry_clm_norm R f) 2
  have hDn : (∑ i, ‖DU i‖ ^ 2) ≤ (∑ i, ‖P i‖ ^ 2) * ‖v‖ ^ 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_pow] using
      pow_le_pow_left₀ (norm_nonneg (DU i)) (uncurry_clm_norm (P i) v) 2
  have hnorm : ‖U‖ ^ 2 + (∑ i, ‖DU i‖ ^ 2) + ‖F‖ ^ 2 ≤
      N * (‖v‖ ^ 2 + ‖f‖ ^ 2) := by
    dsimp only [N]
    nlinarith only [hUn, hFn, hDn, sq_nonneg ‖v‖, sq_nonneg ‖f‖,
      mul_nonneg (sq_nonneg ‖Q‖) (sq_nonneg ‖f‖),
      mul_nonneg hsum (sq_nonneg ‖f‖), mul_nonneg (sq_nonneg ‖R‖) (sq_nonneg ‖v‖)]
  obtain ⟨hU, hDU, hweak⟩ := chart_product_slices q α hO hOc hOs v
  have hF := chart_source_slices q α hO hOc hOs f
  refine ⟨hnorm, hU, hF, hDU, hweak, ?_⟩
  intro hw φ hφ hφc hφs TimeTerm SourceTerm FluxTerm
  have hρ := (chart_density_smooth hg α hOs).continuousOn.mono
    (prod_mono hKD Subset.rfl)
  have hA := fun i j => (chart_weighted_smooth hg α hOs i j).continuousOn.mono
    (prod_mono hKD Subset.rfl)
  have hbase := product_test_integrabilities hT.le hO hOc ρ (fun _ => 0) A
    hρ continuousOn_const hA U F DU (0 : Lp ℝ 2 μO) φ hφ
  have htime : Integrable TimeTerm μ := hbase.2.1
  have hsource : Integrable SourceTerm μ := hbase.2.2.1
  have hcurv := hbase.2.2.2.1
  have hflux := hbase.2.2.2.2.1
  have hflux' : Integrable FluxTerm μ := by
    dsimp only [FluxTerm, μ, μO, ν, timeMeasure]
    simpa only [spatial_fderiv_eq hφ, Prod.mk.eta] using hflux
  refine ⟨htime, hsource, hflux', ?_⟩
  have hphys := physical_chart_spacetime q g hT hb v f hw α hO hOc hOs φ hφ hφc hφs
  have hphys' : (∫ r in Icc (0 : ℝ) T,
      (∫ y in O, ρ (r, y) * scalarH1ToL2 q (v r) (κ y) *
        fderiv ℝ φ (r, y) (1, 0)) +
      (∫ y in O, ρ (r, y) * f r (κ y) * φ (r, y)) -
      (∫ y in O, ρ (r, y) * 0 * scalarH1ToL2 q (v r) (κ y) * φ (r, y)) -
      (∫ y in O, ∑ i, ∑ j, A i j (r, y) * P i (v r) y *
        fderiv ℝ (fun z => φ (r, z)) y (EuclideanSpace.single j 1))) =
      -(∫ y in O, ρ (0, y) * 0 * φ (0, y)) := by
    simpa only [mul_zero, zero_mul, integral_zero, sub_zero, neg_zero] using hphys
  have he := product_test_equation ρ (fun _ => 0) U F A (fun i => DU i)
    (fun r y => scalarH1ToL2 q (v r) (κ y)) (fun r y => f r (κ y))
    (fun i r => P i (v r)) (fun _ => 0) (fun _ => 0) φ
    hU hF hDU EventuallyEq.rfl htime hsource hcurv hflux hphys'
  have hz : (∫ p, TimeTerm p + SourceTerm p - FluxTerm p ∂μ) = 0 := by
    dsimp only [TimeTerm, SourceTerm, FluxTerm, μ, μO, ν, timeMeasure]
    simp only [mul_zero, zero_mul, integral_zero, sub_zero, neg_zero,
      spatial_fderiv_eq hφ, Prod.mk.eta] at he
    exact he
  have hsplit := integral_sub (htime.add hsource) hflux'
  simp only [Pi.add_apply] at hsplit
  rw [hsplit, integral_add htime hsource] at hz
  linarith only [hz]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
