/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineDirectionalSeedChartFamily
import RicciFlow.VolumeDichotomy.RegularSliceCompactMass
import DifferentialGeometry.Topology.LocallyUniformConvergence

/-! # Moving an ordinary gradient-excess integral through the prescribed slice embeddings -/
noncomputable section
open Set Filter Function MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

private theorem integral_of_nonnegative_supported_on_compact
    {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [T2Space Z]
    (μ : Measure Z) {C : Set Z} (hC : IsCompact C)
    (w : Z → ℝ) (cw : Continuous w) (pos : ∀ x, 0 ≤ w x) (support : ∀ x ∉ C, w x = 0) :
    (∫ x, w x ∂μ) = ((μ.withDensity (fun x => ENNReal.ofReal (w x))).real C) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero support,
    integral_eq_lintegral_of_nonneg_ae (.of_forall pos) cw.aestronglyMeasurable,
    Measure.real,withDensity_apply _ hC.measurableSet]

/-- A smooth compactly supported seed is extended by zero on each actual
closed row. The positive excess of its gradient length has convergent global
ordinary integrals, even when the boundary of its support has positive measure. -/
theorem closedChart_gradient_excess_integral_tendsto
    {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (g : SmoothRiemannianMetric (𝓡 d) M)
    (e : ℕ → M → N) (he : ∀ i, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (e i))
    (hi : ∀ i, Injective (e i))
    (hg : MetricCInfConvergenceOnCompacts (fun i => localPullMetric (G i) (e i) (he i)) g g)
    (a : M → ℝ) (sa : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ a) (compact : HasCompactSupport a)
    (L : ℝ) (hL : 0 ≤ L) :
    let f (i : ℕ) := (e i).extend a 0
    let excess (q : ℝ) := max (Real.sqrt q - L) 0
    Tendsto (fun i => ∫ y, excess (normGradSqFun (G i) (f i) y)
        ∂riemannianVolumeMeasure 𝓘(ℝ,E) N (G i))
      atTop (𝓝 (∫ x, excess (normGradSqFun g a x) ∂riemannianVolumeMeasure (𝓡 d) M g)) := by
  classical
  intro f excess
  let : BorelSpace M := ⟨rfl⟩
  let : BorelSpace N := ⟨rfl⟩
  let C := tsupport a
  let m (i : ℕ) := localPullMetric (G i) (e i) (he i)
  let u (i : ℕ) := normGradSqFun (G i) (f i)
  let v := normGradSqFun g a
  have ce : Continuous excess := (Real.continuous_sqrt.sub continuous_const).max continuous_const
  have e0 : excess 0 = 0 := by simp [excess, neg_nonpos.mpr hL]
  have sf i := closedLine_compact_chart_seed_smooth (e i) (he i) (hi i) sa compact
  have eq i : f i ∘ e i = a := funext ((hi i).extend_apply a 0)
  have jet (x : M) : MapCInfConvergenceOnCompacts (extChartAt (𝓡 d) x).target
      (fun j => scalarOnE (I := 𝓡 d) x (f j ∘ e j)) (scalarOnE (I := 𝓡 d) x a) := by
    simp_rw [eq]
    exact mapCInfConvergence_const _
  have localEnergy := closedLine_directional_seed_chart_family G g e he hi hg f a a
    (.of_forall sf) sa sa compact jet
  have lim : TendstoLocallyUniformly (fun i => u i ∘ e i) v atTop := localEnergy.2
  have cv : Continuous v := (normGradSqFun_contMDiff g sa).continuous
  have cu (i : ℕ) : Continuous (u i) := (normGradSqFun_contMDiff (G i) (sf i)).continuous
  have profile : TendstoLocallyUniformly (fun i x => excess (u i (e i x))) (excess ∘ v) atTop :=
    tendstoLocallyUniformlyOn_univ.mp (lim.tendstoLocallyUniformlyOn.comp_of_continuousAt
      cv.continuousOn (fun _ _ => ce.continuousAt))
  have mass := tendsto_real_withDensity_on_isCompact (gs := m) (g := g)
    (fun S hS => hg S hS 0) (.of_forall fun i => ce.comp ((cu i).comp (he i).contMDiff.continuous))
    profile compact
  have target : (∫ x, excess (v x) ∂riemannianVolumeMeasure (𝓡 d) M g) =
      ((riemannianVolumeMeasure (𝓡 d) M g).withDensity
        (fun x => ENNReal.ofReal (excess (v x)))).real C := by
    apply integral_of_nonnegative_supported_on_compact _ compact _ (ce.comp cv)
      (fun _ => le_max_right _ _)
    intro x hx
    change excess (g.inner x (gradientFun g a x) (gradientFun g a x)) = 0
    rw [RicciFlow.Geometry.Operator.gradientFun_eq_zero_of_notMem_tsupport g hx,map_zero]
    exact e0
  rw [target]
  apply mass.congr'
  filter_upwards [localEnergy.1] with i data
  let W := excess ∘ u i
  have zero (y : N) (hy : y ∉ e i '' C) : W y = 0 := by
    by_cases hr : y ∈ range (e i)
    · obtain ⟨x,rfl⟩ := hr
      have ux : u i (e i x) = 0 := data.2.2 x (fun hx => hy ⟨x,hx,rfl⟩)
      exact (congrArg excess ux).trans e0
    · have ext : (e i).extend (u i ∘ e i) 0 = u i := data.2.1
      have ux := congrFun ext y
      rw [extend_apply' _ _ _ hr,Pi.zero_apply] at ux
      exact (congrArg excess ux.symm).trans e0
  let μ := riemannianVolumeMeasure (𝓡 d) M (m i)
  let ν := riemannianVolumeMeasure 𝓘(ℝ, E) N (G i)
  change (μ.withDensity (fun x => ENNReal.ofReal (W (e i x)))).real C = ∫ y, W y ∂ν
  refine Eq.trans ?_ (integral_of_nonnegative_supported_on_compact ν
    (compact.image (he i).contMDiff.continuous) W (ce.comp (cu i))
    (fun _ => le_max_right _ _) zero).symm
  unfold Measure.real
  rw [withDensity_apply _ compact.measurableSet,
    withDensity_apply _ (compact.image (he i).contMDiff.continuous).measurableSet]
  exact congrArg ENNReal.toReal
    (DifferentialGeometry.Geometry.Measure.setLIntegral_image_of_injective_local_isometry
      (m i) (G i) (e i) (he i) (hi i) (fun _ _ _ => localPullMetric_inner _ _ _ _ _ _)
      C (fun y => ENNReal.ofReal (W y))).symm

end RicciFlow.VolumeDichotomy
