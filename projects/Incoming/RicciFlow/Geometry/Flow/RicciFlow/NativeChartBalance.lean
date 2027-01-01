/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeReverseTesting
import RicciFlow.Analysis.Sobolev.NativeScalarChartSpacetime

/-! # Chart equation from physical slice witnesses -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Transfer conservative testing using a possibly unrelated H¹ witness at
each good time. The joint representatives are fixed before any test. -/
def nativeChartBalanceContract (g : ℝ → SmoothRiemannianMetric I M) : Prop :=
  ∀ d : ℝ, 0 < d →
    let τ := timeMeasure d
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    ∀ k : ∀ r, Lp ℝ 2 (μ r),
      (∀ᵐ r ∂τ, ∃ v : TensorH1Compl (g r) 0 0, scalarH1ToL2 (g r) v = k r) →
      (∀ φ : ℝ × M → ℝ, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
        (∀ x, φ (0, x) = 0) → (∀ x, φ (d, x) = 0) →
        (∫ r, ∫ x, k r x * (deriv (fun s => φ (s, x)) r +
          laplacian (Geometry.Connection.LeviCivita (g r)) (g r) (fun y => φ (r, y)) x)
            ∂μ r ∂τ) = 0) →
      ∀ (β : M) (O : Set Eucl), IsOpen O → IsCompact (closure O) →
        closure O ⊆ Chart.chartTargetEuclid (I := I) β →
        let κ := scalarHeatChartInverse (I := I) β
        let ν := (volume : Measure Eucl).restrict O
        let σ := τ.prod ν
        let F := fun r y => k r (κ y)
        ∀ (U : Lp ℝ 2 σ) (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 σ),
          (∀ᵐ r ∂τ, (fun y => U (r, y)) =ᵐ[ν] F r) →
          (∀ᵐ r ∂τ, ∀ i, DeGiorgi.HasWeakPartialDeriv i (fun y => D i (r, y)) (F r) O) →
          ∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            tsupport φ ⊆ Ioo 0 d ×ˢ O →
            (∫ r, ((∫ y in O, densityOnEuclid (g r) β y * U (r, y) *
                fderiv ℝ φ (r, y) (1, 0)) -
              (∫ y in O, ∑ i, ∑ j, weightedInvGramOnEuclid (g r) β i j y * D i (r, y) *
                fderiv ℝ (fun z => φ (r, z)) y (EuclideanSpace.single j 1))) ∂τ) = 0

open private chart_time_derivative chart_time_zero scalar_laplacian_chart from
  RicciFlow.Analysis.Sobolev.NativeScalarChartSpacetime
open private integral_chartPullback from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryChartEquation

private lemma chart_slice_balance (g : SmoothRiemannianMetric I M) (β : M)
    {O : Set Eucl} (ho : IsOpen O) (hc : IsCompact (closure O))
    (hs : closure O ⊆ Chart.chartTargetEuclid (I := I) β)
    (v : TensorH1Compl g 0 0) (u : Eucl → ℝ)
    (w : Fin (Module.finrank ℝ E) → Eucl → ℝ)
    (hu : u =ᵐ[volume.restrict O] fun y =>
      scalarH1ToL2 g v (scalarHeatChartInverse (I := I) β y))
    (hm : ∀ i, MemLp (w i) 2 (volume.restrict O))
    (hw : ∀ i, DeGiorgi.HasWeakPartialDeriv i (w i)
      (fun y => scalarH1ToL2 g v (scalarHeatChartInverse (I := I) β y)) O)
    {ψ θ : Eucl → ℝ} (hp : ContDiff ℝ ∞ ψ) (hpc : HasCompactSupport ψ)
    (hps : tsupport ψ ⊆ O) (ht : ContDiff ℝ ∞ θ) (htc : HasCompactSupport θ)
    (hts : tsupport θ ⊆ O) :
    (∫ y in O, densityOnEuclid g β y * u y * θ y) -
      (∫ y in O, ∑ i, ∑ j, weightedInvGramOnEuclid g β i j y * w i y *
        fderiv ℝ ψ y (EuclideanSpace.single j 1)) =
      ∫ x, scalarH1ToL2 g v x * (Chart.chartPullback I β θ x +
        laplacian (Geometry.Connection.LeviCivita g) g (Chart.chartPullback I β ψ) x)
          ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let k := scalarH1ToL2 g v
  let W := fun i => scalarChartPartial g β ho hc hs i v
  have hb : MetricUniformEquivalentOn (univ : Set M) g g 1 := by
    refine ⟨le_rfl, ?_⟩
    intro x _ z
    simp
  obtain ⟨hψ, _, hΔ, _⟩ := native_scalar_chart_green g g hb β ho hc hs ψ hp hpc hps
  obtain ⟨hθ, hcθ, _⟩ := native_scalar_chart_green g g hb β ho hc hs θ ht htc hts
  have hl : MemLp (laplacian (Geometry.Connection.LeviCivita g) g
      (Chart.chartPullback I β ψ)) 2 μ := by
    exact hΔ.ae_eq (ae_of_all μ fun x => (laplacian_levi_eq g hψ x).symm)
  have hθ' : MemLp (Chart.chartPullback I β θ) 2 μ :=
    hθ.continuous.memLp_of_hasCompactSupport hcθ
  have he (i) : w i =ᵐ[volume.restrict O] (W i : Eucl → ℝ) := by
    have hh := chartRestrictionLp_coeFn g β ho.measurableSet hc hs 2 k
    have hh' := (hw i).congr_ae hh.symm EventuallyEq.rfl
    exact hh'.ae_eq ho (scalarChartPartial_hasWeakPartialDeriv g β ho hc hs v i)
      ((hm i).locallyIntegrable (by norm_num)) ((Lp.memLp _).locallyIntegrable (by norm_num))
  have htime := integral_chartPullback g β (Lp.stronglyMeasurable k).measurable
    ht.continuous.measurable htc (subset_closure.trans hs) hts
  simp_rw [mul_add]
  rw [integral_add]
  · rw [htime, scalar_laplacian_chart g g hb β ho hc hs v ψ hp hpc hps, ← sub_eq_add_neg]
    congr 1
    · apply integral_congr_ae
      filter_upwards [hu] with y hy
      rw [hy]
      rfl
    · apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr he] with y hy
      simp only [hy, W]
  · exact (Lp.memLp k).integrable_mul hθ'
  · exact (Lp.memLp k).integrable_mul hl

/-- Use Green's formula on each good physical slice. Uniqueness of spatial
weak derivatives identifies its canonical partials with the prescribed ones. -/
theorem native_chart_balance (g : ℝ → SmoothRiemannianMetric I M) :
    nativeChartBalanceContract g := by
  intro d _ τ μ k hk ht β O ho hc hs κ ν σ F U D hu hw φ hp hpc hps
  let fp := fun p : ℝ × M => Chart.chartPullback I β (fun y => φ (p.1, y)) p.2
  have htgt : tsupport φ ⊆ (univ : Set ℝ) ×ˢ Chart.chartTargetEuclid (I := I) β :=
    hps.trans (prod_mono (subset_univ _) (subset_closure.trans hs))
  have hfp : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ fp :=
    Chart.chartPullback_contMDiff_prod_of_hasCompactSupport (I := I) β hp hpc htgt
  have hfpc : HasCompactSupport fp :=
    Chart.hasCompactSupport_chartPullback_prod (I := I) (φ := φ) β hpc htgt
  have h0 (x : M) : fp (0, x) = 0 :=
    chart_time_zero β (fun y => image_eq_zero_of_notMem_tsupport
      (f := φ) (fun h => (lt_irrefl (0 : ℝ)) (hps h).1.1)) x
  have hd (x : M) : fp (d, x) = 0 :=
    chart_time_zero β (fun y => image_eq_zero_of_notMem_tsupport
      (f := φ) (fun h => (lt_irrefl d) (hps h).1.2)) x
  let θ := fun p : ℝ × Eucl => fderiv ℝ φ p (1, 0)
  have hθ : ContDiff ℝ ∞ θ :=
    (hp.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hθc : HasCompactSupport θ := hpc.fderiv_apply ℝ (1, 0)
  have hm := ae_all_iff.mpr (fun i => (Lp.memLp (D i)).prodMk_left (by norm_num))
  refine Eq.trans (integral_congr_ae ?_) (ht fp hfp hfpc h0 hd)
  filter_upwards [hk, hu, hw, hm] with r ⟨v, hv⟩ hur hwr hmr
  dsimp only [F] at hur hwr
  rw [← hv] at hur hwr ⊢
  dsimp only [fp]
  simp_rw [chart_time_derivative β hp]
  have h1 : tsupport (fun y => φ (r, y)) ⊆ O := by
    intro y hy
    exact (hps (tsupport_comp_subset_preimage φ
      (continuous_const.prodMk continuous_id) hy)).2
  have h2 : tsupport (fun y => θ (r, y)) ⊆ O := by
    intro y hy
    have hh := tsupport_comp_subset_preimage θ (continuous_const.prodMk continuous_id) hy
    exact (hps (tsupport_fderiv_apply_subset ℝ (1, 0) hh)).2
  exact chart_slice_balance (g r) β ho hc hs v (fun y => U (r, y)) (fun i y => D i (r, y))
    hur hmr hwr (hp.comp (contDiff_const.prodMk contDiff_id)) (hpc.comp_prodMk_right r) h1
    (hθ.comp (contDiff_const.prodMk contDiff_id)) (hθc.comp_prodMk_right r) h2

end DifferentialGeometry.PDE.RicciFlow
end
