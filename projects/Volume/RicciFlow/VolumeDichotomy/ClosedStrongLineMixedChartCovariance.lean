/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedGaussianMixedLimitEstimate
import RicciFlow.VolumeDichotomy.ClosedLineMixedCompactHeatSeed
import RicciFlow.VolumeDichotomy.ClosedLineAbsoluteDirectionalHeatSeed

/-! # Curvature-free mixed Gaussian comparison for a compact seed on an earlier chart -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Bamler.Structure RicciFlow.Geometry.Operator
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
universe v
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

/-- At a prescribed later point choose physical poles before all earlier charts and compact
smooth tests. Their limiting mixed cosine covariance costs only the absolute derivative of
the earlier seed in the actual signed height direction. -/
theorem closedStrongLine_mixed_covariance_on_compact_earlier_chart
    {h : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0))
    (y : ℕ → Fin 1 → ℝ → N → ℝ) {J : Set ℝ} (R : MetricFlowPair J)
    (φ : R.flow.RegularChart) (t : φ.times) (acc : IsLeftAccumulationTime R.times t.val)
    {s : ℝ} (hst : s < t.val) (hth : t.val < h) (x₀ : φ.Carrier)
    (ξ : ℕ → ℕ) (hξ : Tendsto ξ atTop atTop) :
    let H (n : ℕ) := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (H n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) →
    ∀ c : RegularSliceComparison (φ.metric t.val) x₀ (fun i => g (ξ i) t.val)
        (fun i => conjugateKernelMeasure (g (ξ i)) (H (ξ i)) h (p (ξ i)) t.val)
        (fun B => (R.conjugate.probability ⟨t.val,φ.times_subset t.property⟩ : Measure _).real
          (φ.slice t '' B)), ∀ x : c.domain,
    let n (i : ℕ) := ξ (c.seq i)
    ∃ z : ℕ → c.domain, Tendsto z atTop (𝓝 x) ∧
      ∀ {d : ℕ} {V : Type v} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin d)) V]
        [IsManifold (𝓡 d) ∞ V] [T2Space V] [SigmaCompactSpace V]
        (m : SmoothRiemannianMetric (𝓡 d) V) (e : ℕ → V → N)
        (he : ∀ i, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ,E) ∞ (e i)), (∀ i, Injective (e i)) →
        MetricCInfConvergenceOnCompacts (fun i => localPullMetric (g (n i) s) (e i) (he i)) m m →
      ∀ (u a k : V → ℝ), ContMDiff (𝓡 d) 𝓘(ℝ) ∞ u → ContMDiff (𝓡 d) 𝓘(ℝ) ∞ a →
        HasCompactSupport a →
        (∀ w : V, MapCInfConvergenceOnCompacts (extChartAt (𝓡 d) w).target
          (fun i => scalarOnE (I := 𝓡 d) w (y (n i) 0 s ∘ e i)) (scalarOnE (I := 𝓡 d) w u)) →
        TendstoLocallyUniformly (fun i w => H (n i) (c.embed i (z i)) t.val (e i w) s) k atTop →
      ∀ b : ℝ, Tendsto (fun i => y (n i) 0 t.val (c.embed i (z i))) atTop (𝓝 b) →
      ∀ l θ : ℝ, let μ := riemannianVolumeMeasure (𝓡 d) V m
        |(∫ w in tsupport a, k w * a w ∂μ) * (∫ v, Real.cos (l*v-θ)
          ∂ProbabilityTheory.gaussianReal b (2 * Real.toNNReal (t.val-s))) -
          ∫ w in tsupport a, k w * (a w * Real.cos (l*u w-θ)) ∂μ| ≤
        2*|l| * ((t.val-s) * ∫ w in tsupport a, k w *
          |m.inner w (gradientFun m u w) (gradientFun m a w)| ∂μ) := by
  intro H split c x n
  let ν i (z : N) r := conjugateKernelMeasure (g (n i)) (H (n i)) t.val z r
  obtain ⟨z,hz,lim⟩ := closedStrongLine_regular_point_mixed_limit_estimate hh g hg p hlim
    y R φ t acc hst hth x₀ ξ hξ split c x
  refine ⟨z,hz,?_⟩
  intro d V _ _ _ _ _ m e he hin met u a k su sa hc hj hkernel b height l θ μ
  let G i := g (n i)
  let K i := H (n i)
  let X i := c.embed i (z i)
  let Y i := y (n i) 0 s
  let f i := (e i).extend a 0
  let D i w := (G i s).inner w (gradientFun (G i s) (Y i) w) (gradientFun (G i s) (f i) w)
  have late : Tendsto n atTop atTop := hξ.comp c.strict.tendsto_atTop
  have band := late.eventually (closedStrongLine_eventually_contains_physical_band hst.le hth hlim)
  have rows : ∀ᶠ i in atTop, IsEvolvingHeatKernel (G i) s t.val (K i) ∧
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (Y i) := by
    filter_upwards [band,late.eventually split] with i inside row
    have src := inside.trans (closedStrongLineAdmissibleDefect_window hh δ (n i))
    have hs := left_mem_Icc.mpr hst.le
    have ht := right_mem_Icc.mpr hst.le
    refine ⟨forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (G i) ordConnected_Icc
      (hg (n i)).locallySmooth s (src hs) t.val (src ht) hst.le,?_⟩
    exact contMDiffOn_univ.mp ((row.smooth 0).comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun _ _ => ⟨inside hs,mem_univ _⟩))
  have hk : ∀ᶠ i in atTop, Continuous (fun w => K i (X i) t.val (e i w) s) :=
    rows.mono fun i hi =>
    (hi.1.smooth.contMDiff_spatial le_rfl hst le_rfl).continuous.comp
    ((continuous_const (y := X i)).prodMk (he i).contMDiff.continuous)
  have asMeasure (F : ℕ → N → ℝ) (v : ℝ) (cv : Tendsto (fun i =>
      kernelEvolution (G i) (K i) s (F i) t.val (X i)) atTop (𝓝 v)) :
      Tendsto (fun i => ∫ w, F i w ∂ν i (X i) s) atTop (𝓝 v) :=
    cv.congr' (rows.mono fun i hi =>
      hi.1.kernelEvolution_eq_integral le_rfl hst.le le_rfl (X i) (F i))
  have earlier := closedLine_locally_uniform_of_slice_jets (fun i => Y i ∘ e i) u hj
  have fixed : TendstoLocallyUniformly (fun _ : ℕ => a) a atTop := fun U hU _ =>
    ⟨univ,univ_mem,.of_forall fun _ _ _ => refl_mem_uniformity hU⟩
  have single := closedLine_moving_pole_compact_seed G K s (fun _ => t.val) X
    (.of_forall fun _ => hst)
    e he hin m met (fun _ => a) a k (.of_forall fun _ => sa.continuous) fixed hk hkernel hc
    (.of_forall fun _ _ => image_eq_zero_of_notMem_tsupport)
  have phase : UniformContinuous (fun v : ℝ => Real.cos (l*v-θ)) :=
    Real.lipschitzWith_cos.uniformContinuous.comp
      (((lipschitzWith_smul l (β := ℝ)).uniformContinuous).sub uniformContinuous_const)
  have mixed := closedLine_moving_pole_mixed_compact_seed G K s (fun _ => t.val) X
    (.of_forall fun _ => hst) e he hin m met a sa.continuous hc Y u k _ phase
    (rows.mono fun i hi => hi.2.continuous.comp (he i).contMDiff.continuous) earlier hk hkernel
  have vert := closedLine_moving_pole_absolute_directional_seed G K s (fun _ => t.val) X
    (.of_forall fun _ => hst) e he hin m met Y u a k (rows.mono fun _ hi => hi.2)
    su sa hc hj hk hkernel
  obtain ⟨B,bnd⟩ := hc.exists_bound_of_continuousOn sa.continuous.continuousOn
  obtain ⟨C,en⟩ := closedLine_compact_chart_seed_initial_energy m (fun i => G i s)
    e he hin met sa hc
  apply lim f (max 0 B) C l θ _ _ _ b _ _ (asMeasure f _ single)
    (asMeasure _ _ mixed) (asMeasure (fun i w => |D i w|) _ vert) height
  · refine .of_forall fun i => ⟨closedLine_compact_chart_seed_smooth _ (he i) (hin i) sa hc,?_⟩
    intro w
    by_cases hw : w ∈ range (e i)
    · obtain ⟨x,rfl⟩ := hw
      rw [show f i (e i x) = a x from (hin i).extend_apply _ _ _]
      by_cases hx : x ∈ tsupport a
      · exact (bnd x hx).trans (le_max_right _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx,abs_zero]; exact le_max_left _ _
    · rw [show f i w = 0 from extend_apply' _ (0 : N → ℝ) _ hw,abs_zero]; exact le_max_left _ _
  · filter_upwards [en,rows] with i bound hi
    exact bound _ (hi.1.isProbabilityMeasure_conjugate le_rfl hst.le le_rfl (X i))

end RicciFlow.VolumeDichotomy
