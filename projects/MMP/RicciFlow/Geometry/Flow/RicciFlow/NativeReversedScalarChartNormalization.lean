/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NativeScalarChartSpacetime
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarNativePDE
import RicciFlow.Geometry.Metric.Family.CurvatureContinuity
import RicciFlow.Analysis.Sobolev.NativeMetricWeakInteriorRegularity
import DifferentialGeometry.Analysis.Sobolev.WeakDerivativeWeight

/-! # Actual reversed-time density normalization -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology InnerProductSpace ENNReal BigOperators
open DifferentialGeometry.PDE.RicciFlow
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The actual scalar curvature correction for the same native scalar and physical source. -/
def nativeReversedScalarChartNormalizationContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (q : SmoothRiemannianMetric I M)
    {c T : ℝ} (hT : 0 < T) (α : M) {O : Set Eucl}
    (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) : Prop :=
  let g := fun r => S.family.metric (c - r)
  let ν := timeMeasure T
  let μO := (volume : Measure Eucl).restrict O
  let μ := ν.prod μO
  let R := chartRestrictionLp q α hO.measurableSet hOc hOs 2
  let Q := R.comp (scalarH1ToL2 q)
  let P := fun i => scalarChartPartial q α hO hOc hOs i
  let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2
  let A := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g p.1) α i j p.2
  let σ := fun p : ℝ × Eucl => metricScalarAt (g p.1) (κ p.2)
  (∀ r ∈ Icc (0 : ℝ) T, ∀ y ∈ O,
    HasDerivAt (fun t => ρ (t, y)) (σ (r, y) * ρ (r, y)) r) ∧
  ∃ N : ℝ, 1 ≤ N ∧
    ∀ (v : timeL2 (TensorH1Compl q 0 0) T)
      (f : timeL2 (Lp ℝ 2 (riemannianVolumeMeasure I M q)) T),
      let U := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Q.compLpL 2 ν v)
      let DU := fun i => Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        ((P i).compLpL 2 ν v)
      let F := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (R.compLpL 2 ν f)
      ∃ G : Lp ℝ 2 μ,
        (‖G‖ ^ 2 ≤ N * (‖v‖ ^ 2 + ‖f‖ ^ 2)) ∧
        (G =ᵐ[μ] fun p => F p - σ p * U p) ∧
        (nativeScalarSpacetimeTesting q g hT v f →
          ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ Ioo (0 : ℝ) T ×ˢ O →
            Integrable (fun p => U p * fderiv ℝ φ p (1, 0)) μ ∧
            Integrable (fun p => G p * φ p) μ ∧
            (∀ i j, Integrable (fun p => A i j p * DU i p *
              fderiv ℝ (fun z => φ z / ρ z) p (0, EuclideanSpace.single j 1)) μ) ∧
            (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μ) =
              (∑ i, ∑ j, ∫ p, A i j p * DU i p *
                fderiv ℝ (fun z => φ z / ρ z) p (0, EuclideanSpace.single j 1) ∂μ) -
              ∫ p, G p * φ p ∂μ)

open private chart_density_derivative chart_density_smooth chart_weighted_smooth from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryChartEquation
open private compact_product_memLp_top scalarLpMultiplier scalarLpMultiplier_coeFn from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryInteriorRegularity

omit [SigmaCompactSpace M] in
private lemma reversed_chart_density_derivative {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (c r : ℝ) (hr : c - r ∈ D.regular) (α : M) {y : Eucl}
    (hy : y ∈ Chart.chartTargetEuclid (I := I) α) :
    HasDerivAt (fun t => densityOnEuclid (S.family.metric (c - t)) α y)
      (metricScalarAt (S.family.metric (c - r))
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          densityOnEuclid (S.family.metric (c - r)) α y) r := by
  have hpde (x : M) (v w : TangentSpace I x) :
      HasDerivAt (fun t => (S.family.metric t).inner x v w)
        (-2 * ricciTensor (S.family.metric (c - r)) x v w) (c - r) := by
    simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using
      metricDerivAt S hS ⟨c - r, hr⟩ x v w
  have hd := chart_density_derivative hS.smoothMetric hr hpde α hy
  have he := hd.comp r ((hasDerivAt_const r c).sub (hasDerivAt_id r))
  convert he using 1
  · rfl
  · ring

private def reversedInterval (D : RealTimeInterval) (c : ℝ) : RealTimeInterval where
  carrier := {t : ℝ | c - t ∈ D.carrier}
  regular := {t : ℝ | c - t ∈ D.regular}
  initial := c - D.initial
  initial_mem := by
    change c - (c - D.initial) ∈ D.carrier
    simpa only [sub_sub_cancel] using D.initial_mem
  regular_subset := fun _ ht => D.regular_subset ht
  regular_isOpen := D.regular_isOpen.preimage (continuous_const.sub continuous_id)
  regular_mem_nhds := by
    intro t ht
    exact (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
      (D.regular_mem_nhds ht)

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma reversed_metric_smooth {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (c : ℝ) :
    MetricFamilySmoothOn (reversedInterval D c) (fun r => S.family.metric (c - r)) :=
  hS.smoothMetric.comp_time (contDiff_const.sub contDiff_id).contDiffOn
    (continuous_const.sub continuous_id).continuousOn (fun _ ht => ht) (fun _ ht => ht)

omit [SigmaCompactSpace M] in
private lemma chart_scalar_continuous {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    (α : M) {O : Set Eucl} (hOs : O ⊆ Chart.chartTargetEuclid (I := I) α) :
    ContinuousOn (fun p : ℝ × Eucl => metricScalarAt (g p.1)
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm p.2))) (D.regular ×ˢ O) := by
  have hκ : ContinuousOn (fun y : Eucl =>
      (extChartAt I α).symm ((toEuclidean (E := E)).symm y)) O :=
    (continuousOn_extChartAt_symm (I := I) α).comp
      (toEuclidean (E := E)).symm.continuous.continuousOn (by
        intro y hy
        have ht := hOs hy
        rwa [Chart.chartTargetEuclid_eq_preimage_symm] at ht)
  apply hg.metricScalar_continuousOn.comp
    (continuousOn_fst.prodMk (hκ.comp continuousOn_snd (fun p hp => hp.2)))
  exact fun p hp => ⟨hp.1, mem_univ _⟩

private lemma source_norm_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (L : X →L[ℝ] X) (U F : X) :
    ‖F - L U‖ ^ 2 ≤ (2 + 2 * ‖L‖ ^ 2) * (‖U‖ ^ 2 + ‖F‖ ^ 2) := by
  have hn : ‖F - L U‖ ≤ ‖F‖ + ‖L‖ * ‖U‖ :=
    (norm_sub_le F (L U)).trans (add_le_add le_rfl (L.le_opNorm U))
  have hs := pow_le_pow_left₀ (norm_nonneg (F - L U)) hn 2
  nlinarith only [hs, sq_nonneg (‖F‖ - ‖L‖ * ‖U‖), sq_nonneg ‖U‖,
    mul_nonneg (sq_nonneg ‖L‖) (sq_nonneg ‖F‖)]

omit [FiniteDimensional ℝ E] in
private lemma normalized_product_equation {a b : ℝ} {O : Set Eucl} (hO : IsOpen O)
    (ρ σ : ℝ × Eucl → ℝ)
    (A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ)
    (hρ : ContDiffOn ℝ ∞ ρ (Ioo a b ×ˢ O))
    (hρne : ∀ p ∈ Ioo a b ×ˢ O, ρ p ≠ 0)
    (hρtop : MemLp ρ ∞ ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hA : ∀ i j, MemLp (A i j) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hdρ : ∀ p ∈ Ioo a b ×ˢ O, fderiv ℝ ρ p (1, 0) = σ p * ρ p)
    (U F G : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (DU : Fin (Module.finrank ℝ E) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hG : G =ᵐ[(volume.restrict (Icc a b)).prod (volume.restrict O)]
      fun p => F p - σ p * U p)
    (hw : ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ O →
      (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0)
        ∂(volume.restrict (Icc a b)).prod (volume.restrict O)) =
        (∫ p, ∑ i, ∑ j, A i j p * DU i p *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1)
          ∂(volume.restrict (Icc a b)).prod (volume.restrict O)) -
        ∫ p, ρ p * F p * φ p ∂(volume.restrict (Icc a b)).prod (volume.restrict O))
    (φ : ℝ × Eucl → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo a b ×ˢ O) :
    let μ := (volume.restrict (Icc a b)).prod (volume.restrict O)
    Integrable (fun p => U p * fderiv ℝ φ p (1, 0)) μ ∧
    Integrable (fun p => G p * φ p) μ ∧
    (∀ i j, Integrable (fun p => A i j p * DU i p *
      fderiv ℝ (fun z => φ z / ρ z) p (0, EuclideanSpace.single j 1)) μ) ∧
    (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μ) =
      (∑ i, ∑ j, ∫ p, A i j p * DU i p *
        fderiv ℝ (fun z => φ z / ρ z) p (0, EuclideanSpace.single j 1) ∂μ) -
      ∫ p, G p * φ p ∂μ := by
  intro μ
  let ψ := fun p : ℝ × Eucl => φ p / ρ p
  have hψs : tsupport ψ ⊆ tsupport φ := by
    simpa only [ψ, div_eq_mul_inv] using
      (tsupport_mul_subset_left (f := φ) (g := fun p => (ρ p)⁻¹))
  have hψc : HasCompactSupport ψ := hφc.of_isClosed_subset (isClosed_tsupport ψ) hψs
  have hψ : ContDiff ℝ ∞ ψ :=
    (hφ.contDiffOn.div hρ hρne).contDiff_of_tsupport_subset
      (isOpen_Ioo.prod hO) (hψs.trans hφs)
  have hU := (Lp.memLp U).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hF := (hρtop.fun_mul (r := 2) (Lp.memLp F)).locallyIntegrable (by norm_num)
  have ht : Integrable (fun p => U p * fderiv ℝ φ p (1, 0)) μ :=
    hU.integrable_smul_right_of_hasCompactSupport
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hφc.fderiv_apply (𝕜 := ℝ) (1, 0))
  have hs : Integrable (fun p => G p * φ p) μ :=
    (Lp.memLp G).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      |>.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc
  have hi (i j : Fin (Module.finrank ℝ E)) : Integrable (fun p =>
      A i j p * DU i p * fderiv ℝ ψ p (0, EuclideanSpace.single j 1)) μ :=
    ((hA i j).fun_mul (r := 2) (Lp.memLp (DU i))).locallyIntegrable (by norm_num)
      |>.integrable_smul_right_of_hasCompactSupport
        ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hψc.fderiv_apply (𝕜 := ℝ) (0, EuclideanSpace.single j 1))
  refine ⟨ht, hs, hi, ?_⟩
  have he := integral_fderiv_eq_of_weighted_identity (isOpen_Ioo.prod hO) (1, 0)
    hU hF hρ hρne (fun θ => ∫ p, ∑ i, ∑ j, A i j p * DU i p *
      fderiv ℝ θ p (0, EuclideanSpace.single j 1) ∂μ) hw hφ hφc hφs
  have hcorr : (∫ p, ((ρ p)⁻¹ * (ρ p * F p) -
      ((ρ p)⁻¹ * fderiv ℝ ρ p (1, 0)) * U p) * φ p ∂μ) = ∫ p, G p * φ p ∂μ := by
    apply integral_congr_ae
    filter_upwards [hG] with p hp
    rw [hp]
    by_cases hps : p ∈ Ioo a b ×ˢ O
    · rw [hdρ p hps]
      field_simp [hρne p hps]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hps (hφs h))]
      simp only [mul_zero]
  have hflux : (∫ p, ∑ i, ∑ j, A i j p * DU i p *
      fderiv ℝ ψ p (0, EuclideanSpace.single j 1) ∂μ) =
      ∑ i, ∑ j, ∫ p, A i j p * DU i p *
        fderiv ℝ ψ p (0, EuclideanSpace.single j 1) ∂μ := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hi i j)
  rw [hcorr, hflux] at he
  exact he

/-- The actual reversed density produces the curvature-corrected native L2 source and PDE. -/
theorem native_reversed_scalar_chart_normalization {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (q : SmoothRiemannianMetric I M) {c T C : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) q (S.family.metric (c - t)) C)
    (α : M) {O : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α) :
    nativeReversedScalarChartNormalizationContract S q (c := c) hT α hO hOc hOs := by
  classical
  unfold nativeReversedScalarChartNormalizationContract
  intro g ν μO μ R Q P κ ρ A σ
  have hg : MetricFamilySmoothOn (reversedInterval D c) g := reversed_metric_smooth S hS c
  have hKD : Icc (0 : ℝ) T ⊆ (reversedInterval D c).regular := hreg
  have hρclosed := (chart_density_smooth hg α hOs).continuousOn.mono
    (prod_mono hKD Subset.rfl)
  have hρtop : MemLp ρ ∞ μ := compact_product_memLp_top hO.measurableSet hOc hρclosed
  have hσtop : MemLp σ ∞ μ := compact_product_memLp_top hO.measurableSet hOc
    ((chart_scalar_continuous hg α hOs).mono (prod_mono hKD Subset.rfl))
  have hA (i j : Fin (Module.finrank ℝ E)) : MemLp (A i j) ∞ μ :=
    compact_product_memLp_top hO.measurableSet hOc
      ((chart_weighted_smooth hg α hOs i j).continuousOn.mono
        (prod_mono hKD Subset.rfl))
  have hdρ : ∀ r ∈ Icc (0 : ℝ) T, ∀ y ∈ O,
      HasDerivAt (fun t => ρ (t, y)) (σ (r, y) * ρ (r, y)) r := by
    intro r hr y hy
    exact reversed_chart_density_derivative S hS c r (hreg r hr) α (hOs (subset_closure hy))
  refine ⟨hdρ, ?_⟩
  have hρ : ContDiffOn ℝ ∞ ρ (Ioo (0 : ℝ) T ×ˢ O) :=
    (chart_density_smooth hg α (subset_closure.trans hOs)).mono
      (prod_mono (Ioo_subset_Icc_self.trans hKD) Subset.rfl)
  have hρne : ∀ p ∈ Ioo (0 : ℝ) T ×ˢ O, ρ p ≠ 0 := fun p hp =>
    (densityOnEuclid_pos (g p.1) α (hOs (subset_closure hp.2))).ne'
  have hdρfull : ∀ p ∈ Ioo (0 : ℝ) T ×ˢ O,
      fderiv ℝ ρ p (1, 0) = σ p * ρ p := by
    intro p hp
    have hh := (hρ.differentiableOn (by simp) p hp).differentiableAt
      ((isOpen_Ioo.prod hO).mem_nhds hp)
    have ht := hh.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    exact ht.unique (hdρ p.1 ⟨hp.1.1.le, hp.1.2.le⟩ p.2 hp.2)
  let L := scalarLpMultiplier hσtop
  let K := 2 + 2 * ‖L‖ ^ 2
  have hK : 1 ≤ K := by dsimp only [K]; linarith only [sq_nonneg ‖L‖]
  obtain ⟨Nchart, hNchart, hchart⟩ :=
    native_scalar_chart_spacetime q g (reversedInterval D c) hg hT hKD hb α hO hOc hOs
  refine ⟨K * Nchart, ?_, ?_⟩
  · calc
      1 = 1 * 1 := by norm_num
      _ ≤ K * Nchart := mul_le_mul hK hNchart zero_le_one (zero_le_one.trans hK)
  intro v f U DU F
  have hdata := hchart v f
  let G := F - L U
  have hG : G =ᵐ[μ] fun p => F p - σ p * U p := by
    filter_upwards [Lp.coeFn_sub F (L U), scalarLpMultiplier_coeFn hσtop U] with p hp hm
    exact hp.trans (congrArg (fun z : ℝ => F p - z) hm)
  have hinput : ‖U‖ ^ 2 + ‖F‖ ^ 2 ≤ Nchart * (‖v‖ ^ 2 + ‖f‖ ^ 2) := by
    have hs : 0 ≤ ∑ i, ‖DU i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith only [hdata.1, hs]
  have hbound : ‖G‖ ^ 2 ≤ K * Nchart * (‖v‖ ^ 2 + ‖f‖ ^ 2) := by
    calc
      _ ≤ K * (‖U‖ ^ 2 + ‖F‖ ^ 2) := source_norm_bound L U F
      _ ≤ K * (Nchart * (‖v‖ ^ 2 + ‖f‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hinput (zero_le_one.trans hK)
      _ = _ := (mul_assoc _ _ _).symm
  refine ⟨G, hbound, hG, ?_⟩
  intro hw φ hφ hφc hφs
  have hweighted := fun θ hθ hθc hθs => (hdata.2.2.2.2.2 hw θ hθ hθc hθs).2.2.2
  exact normalized_product_equation hO ρ σ A hρ hρne hρtop hA hdρfull U F G DU hG
    hweighted φ hφ hφc hφs

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
