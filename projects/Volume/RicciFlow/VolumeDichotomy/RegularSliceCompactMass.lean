/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularComparisonCore
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitDensityIdentity
import RicciFlow.Bamler.MetricFlow.SliceMeasurableEmbedding
import DifferentialGeometry.Geometry.Measure.LocalIsometry

/-! # Compact masses from smooth metric and locally uniform density convergence

The sets remain fixed in the source chart. Dominated convergence therefore
applies to every compact set, without a condition on its boundary measure.
-/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u v

section CompactDensity
variable {d : ℕ} {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) D] [IsManifold (𝓡 d) ∞ D]
  [T2Space D] [SigmaCompactSpace D]
private local instance : MeasurableSpace D := borel D
private local instance : BorelSpace D := ⟨rfl⟩

/-- Locally uniform density convergence and order-zero metric convergence give real
mass convergence on every compact, including compacts of positive boundary mass. -/
theorem tendsto_real_withDensity_on_isCompact
    {gs : ℕ → SmoothRiemannianMetric (𝓡 d) D} {g : SmoothRiemannianMetric (𝓡 d) D}
    (hmetric : ∀ K : Set D, IsCompact K → MetricCPConvergenceOn K 0 gs g g)
    {w : ℕ → D → ℝ} {w' : D → ℝ} (hw : ∀ᶠ i in atTop, Continuous (w i))
    (hwlim : TendstoLocallyUniformly w w' atTop) {C : Set D} (hC : IsCompact C) :
    Tendsto (fun i => ((riemannianVolumeMeasure (𝓡 d) D (gs i)).withDensity
        (fun x => ENNReal.ofReal (w i x))).real C) atTop
      (𝓝 (((riemannianVolumeMeasure (𝓡 d) D g).withDensity
        (fun x => ENNReal.ofReal (w' x))).real C)) := by
  have : LocallyCompactSpace D := Manifold.locallyCompact_of_finiteDimensional (𝓡 d)
  have := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hw' : Continuous w' := hwlim.continuous hw.frequently
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hw'.continuousOn
  have hev : ∀ᶠ i in atTop, ∀ x ∈ C, dist (w' x) (w i x) < 1 :=
    Metric.tendstoUniformlyOn_iff.mp
      (tendstoLocallyUniformly_iff_forall_isCompact.mp hwlim C hC) 1 one_pos
  have hbound : ∀ᶠ i in atTop, ∀ x ∈ C, w i x ≤ B + 1 := by
    filter_upwards [hev] with i hi x hx
    have hb := hB x hx
    have he := hi x hx
    rw [Real.dist_eq] at he
    rw [Real.norm_eq_abs] at hb
    linarith [le_abs_self (w' x), neg_le_abs (w' x - w i x)]
  have hconv := tendsto_setLIntegral_of_dominated_convergence_of_metricDerivNorm gs g
    hC.measurableSet (tendstoUniformlyOn_metricDerivNorm_zero hC (hmetric C hC))
    (fs := fun i x => ENNReal.ofReal (w i x))
    (f := fun x => ENNReal.ofReal (w' x)) (fun _ => ENNReal.ofReal (B + 1))
    (hw.mono fun _ hi => hi.measurable.ennreal_ofReal.aemeasurable)
    (hbound.mono fun _ hi => by
      filter_upwards [ae_restrict_mem hC.measurableSet] with x hx
      exact ENNReal.ofReal_le_ofReal (hi x hx))
    (by
      rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC.measure_lt_top.ne)
    (Eventually.of_forall fun x => ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (hwlim.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)))
  have := IsLocallyFiniteMeasure.withDensity_ofReal (μ := riemannianVolumeMeasure (𝓡 d) D g) hw'
  have hfinite : (∫⁻ x in C, ENNReal.ofReal (w' x) ∂riemannianVolumeMeasure (𝓡 d) D g) ≠ ⊤ := by
    rw [← withDensity_apply _ hC.measurableSet]
    exact hC.measure_lt_top.ne
  simpa only [Measure.real, withDensity_apply _ hC.measurableSet, Function.comp_def] using
    (ENNReal.tendsto_toReal hfinite).comp hconv
end CompactDensity

section Construction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {d : ℕ} {D : Type*} [TopologicalSpace D]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) D] [IsManifold (𝓡 d) ∞ D]
  [T2Space D] [SigmaCompactSpace D]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance : MeasurableSpace D := borel D
private local instance : BorelSpace D := ⟨rfl⟩
private local instance (U : Opens D) : MeasurableSpace U := borel U
private local instance (U : Opens D) : BorelSpace U := ⟨rfl⟩

/-- Construct the comparison from density data on the same maps as metric
convergence. The limit input identifies a measure, and supplies no mass convergence. -/
def RegularSliceComparison.of_density
    (g : SmoothRiemannianMetric (𝓡 d) D) (p : D) (U : Opens D) (hp : p ∈ U)
    (G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (ν : ℕ → Measure N)
    (seq : ℕ → ℕ) (hseq : StrictMono seq) (embed : ℕ → U → N)
    (hdiff : ∀ i, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (embed i))
    (hinj : ∀ i, Injective (embed i))
    (hmetric : MetricCInfConvergenceOnCompacts
      (fun i => localPullMetric (G (seq i)) (embed i) (hdiff i))
      (g.restrictOpen U) (g.restrictOpen U))
    (w : ℕ → N → ℝ) (w' : U → ℝ)
    (hν : ∀ i, ν (seq i) =
      (riemannianVolumeMeasure 𝓘(ℝ, E) N (G (seq i))).withDensity
        (fun x => ENNReal.ofReal (w (seq i) x)))
    (hw : ∀ᶠ i in atTop, Continuous (fun x => w (seq i) (embed i x)))
    (hwlim : TendstoLocallyUniformly (fun i x => w (seq i) (embed i x)) w' atTop)
    {X : Type v} [MeasurableSpace X] (μ : Measure X) (limitMap : D → X)
    (hlimitMap : MeasurableEmbedding (limitMap ∘ (Subtype.val : U → D)))
    (hlimit : letI : SigmaCompactSpace U :=
      isSigmaCompact_iff_sigmaCompactSpace.mp (isSigmaCompact_of_isOpen (𝓡 d) U.isOpen)
      μ.comap (limitMap ∘ (Subtype.val : U → D)) =
      (riemannianVolumeMeasure (𝓡 d) U (g.restrictOpen U)).withDensity
        (fun x => ENNReal.ofReal (w' x))) :
    RegularSliceComparison g p G ν (fun C => μ.real (limitMap '' C)) where
  domain := U
  contains := hp
  seq := seq
  strict := hseq
  embed := embed
  localDiffeo := hdiff
  injective := hinj
  metric := hmetric
  compactMass C hC := by
    let : SigmaCompactSpace U :=
      isSigmaCompact_iff_sigmaCompactSpace.mp (isSigmaCompact_of_isOpen (𝓡 d) U.isOpen)
    have hsource (i : ℕ) : (ν (seq i)).real (embed i '' C) =
        ((riemannianVolumeMeasure (𝓡 d) U
          (localPullMetric (G (seq i)) (embed i) (hdiff i))).withDensity
            (fun x => ENNReal.ofReal (w (seq i) (embed i x)))).real C := by
      unfold Measure.real
      rw [hν, withDensity_apply _ (hC.image (hdiff i).contMDiff.continuous).measurableSet,
        withDensity_apply _ hC.measurableSet]
      congr 1
      exact DifferentialGeometry.Geometry.Measure.setLIntegral_image_of_injective_local_isometry
        _ _ _ (hdiff i) (hinj i) (fun _ _ _ => localPullMetric_inner _ _ _ _ _ _) C _
    have htarget : μ.real (limitMap '' (Subtype.val '' C)) =
        ((riemannianVolumeMeasure (𝓡 d) U (g.restrictOpen U)).withDensity
          (fun x => ENNReal.ofReal (w' x))).real C := by
      unfold Measure.real
      rw [← hlimit]
      congr 1
      simpa only [image_comp] using (hlimitMap.comap_apply μ C).symm
    rw [htarget]
    exact (tendsto_real_withDensity_on_isCompact
      (fun K hK => hmetric K hK 0) hw hwlim hC).congr (fun i => (hsource i).symm)
end Construction

section ClosedPresentation
attribute [local instance] borelOf
private local instance {X : Type*} [TopologicalSpace X] (U : Opens X) : MeasurableSpace U := borel U
private local instance {X : Type*} [TopologicalSpace X] (U : Opens X) : BorelSpace U := ⟨rfl⟩
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The actual distinguished density of a presenting row at the earlier time. -/
def ClosedNoncollapsedLimitPresentation.sliceKernelDensity
    {h b : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh b Q)
    (t : ℝ) (i : ℕ) (y : N) : ℝ :=
  heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc (P.ricciFlow i).locallySmooth
    (P.pole i) h y t

/-- Unfolding the genuine source measure gives its pre-pole heat-kernel density. -/
theorem ClosedNoncollapsedLimitPresentation.sliceKernel_eq_withDensity
    {h b : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh b Q)
    {t : ℝ} (ht : t < h) (i : ℕ) :
    P.sliceKernel t i = (riemannianVolumeMeasure 𝓘(ℝ, E) N (P.metric i t)).withDensity
      (fun y => ENNReal.ofReal (P.sliceKernelDensity t i y)) := by
  unfold ClosedNoncollapsedLimitPresentation.sliceKernel
  exact conjugateKernelMeasure_of_lt _ _ ht _

/-- The exhausting source slabs give continuity of the actual densities eventually,
without requiring the fixed earlier time to lie in every source slab. -/
theorem ClosedNoncollapsedLimitPresentation.eventually_continuous_sliceKernelDensity
    {h b : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh b Q)
    {t : ℝ} (ht : t < h) (seq : ℕ → ℕ) (hseq : StrictMono seq) :
    ∀ᶠ i in atTop, Continuous (P.sliceKernelDensity t (seq i)) := by
  have hd : Tendsto (fun i => (P.depth (seq i) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (P.depth_tendsto.comp hseq.tendsto_atTop)
  filter_upwards [hd.eventually (eventually_gt_atTop (-t))] with i hi
  have hbottom : -((P.depth (seq i) : ℝ) + 1) ≤ t := by linarith
  have htime : t ∈ (closedPoleSlab (P.depth (seq i)) h hh).carrier := ⟨hbottom, ht.le⟩
  have htop : h ∈ (closedPoleSlab (P.depth (seq i)) h hh).carrier :=
    ⟨hbottom.trans ht.le, le_rfl⟩
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric (seq i))
    ordConnected_Icc (P.ricciFlow (seq i)).locallySmooth (c := t) htime h htop ht.le
  exact (hK.smooth.contMDiff_spatial le_rfl ht le_rfl).continuous.comp
    (continuous_const.prodMk continuous_id)

variable {h b : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh b Q)
  (full : Q.times = Iic h)
  (φ : (Q.flow.restrict
    (show Iio h ⊆ Q.times by rw [full]; exact Iio_subset_Iic_self)).RegularChart)
  (t : ℝ) (ht : t ∈ φ.openTimes) (x : φ.Carrier)
private abbrev regularSliceTime : Q.times :=
  ⟨t, (show Iio h ⊆ Q.times by rw [full]; exact Iio_subset_Iic_self) (φ.times_subset ht.1)⟩

variable (U : Opens φ.Carrier) (hx : x ∈ U)
  (seq : ℕ → ℕ) (hseq : StrictMono seq) (embed : ℕ → U → N)
  (hdiff : ∀ i, IsLocalDiffeomorph (𝓡 φ.dim) 𝓘(ℝ, E) ∞ (embed i))
  (hinj : ∀ i, Injective (embed i))
  (hmetric : MetricCInfConvergenceOnCompacts
    (fun i => localPullMetric (P.metric (seq i) t) (embed i) (hdiff i))
    ((φ.metric t).restrictOpen U) ((φ.metric t).restrictOpen U))
  (w' : U → ℝ)
  (hwlim : TendstoLocallyUniformly
    (fun i y => P.sliceKernelDensity t (seq i) (embed i y)) w' atTop)
  (hlimit : letI : SigmaCompactSpace U :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (isSigmaCompact_of_isOpen (𝓡 φ.dim) U.isOpen)
    (Q.conjugate.probability (regularSliceTime full φ t ht) :
      Measure (Q.flow.Slice (regularSliceTime full φ t ht))).comap
      (φ.slice ⟨t, ht.1⟩ ∘ (Subtype.val : U → φ.Carrier)) =
    (riemannianVolumeMeasure (𝓡 φ.dim) U ((φ.metric t).restrictOpen U)).withDensity
      (fun y => ENNReal.ofReal (w' y)))

/-- The conditional one-time smooth-density input produces the exact comparison
for the distinguished probability of the original limit pair in its given chart. -/
def ClosedNoncollapsedLimitPresentation.regularSliceComparison_of_density :
    RegularSliceComparison (φ.metric t) x (fun i => P.metric i t) (P.sliceKernel t)
      (fun C => (Q.conjugate.probability (regularSliceTime full φ t ht) :
      Measure (Q.flow.Slice (regularSliceTime full φ t ht))).real
        (φ.slice ⟨t, ht.1⟩ '' C)) := by
  have hth : t < h := φ.times_subset ht.1
  exact RegularSliceComparison.of_density (φ.metric t) x U hx (fun i => P.metric i t)
    (P.sliceKernel t) seq hseq embed hdiff hinj hmetric (P.sliceKernelDensity t) w'
    (fun i => P.sliceKernel_eq_withDensity hth (seq i))
    ((P.eventually_continuous_sliceKernelDensity hth seq hseq).mono fun i hi =>
      hi.comp (hdiff i).contMDiff.continuous) hwlim _ (φ.slice ⟨t, ht.1⟩)
    ((φ.measurableEmbedding_slice_of_sigmaCompact ht.1).comp
      (U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel U))) hlimit

include hx hseq hinj hmetric hwlim hlimit

/-- Every compact chart set has converging mass for the actual source kernels and
actual limit probability; no boundary-null assumption is needed. -/
theorem ClosedNoncollapsedLimitPresentation.tendsto_sliceKernel_real_image
    (C : Set U) (hC : IsCompact C) :
    Tendsto (fun i => (P.sliceKernel t (seq i)).real (embed i '' C)) atTop
      (𝓝 ((Q.conjugate.probability (regularSliceTime full φ t ht) :
      Measure (Q.flow.Slice (regularSliceTime full φ t ht))).real
        (φ.slice ⟨t, ht.1⟩ '' (Subtype.val '' C)))) :=
  (P.regularSliceComparison_of_density full φ t ht x U hx seq hseq embed hdiff hinj hmetric
    w' hwlim hlimit).compactMass C hC

/-- A checked application to the positive-mass core consumer. Positivity on all
neighborhoods of the selected chart point remains an explicit input. -/
theorem ClosedNoncollapsedLimitPresentation.exists_kernel_core_of_density
    (hm : ∀ C : Set φ.Carrier, C ∈ 𝓝 x → 0 <
      (Q.conjugate.probability (regularSliceTime full φ t ht) :
      Measure (Q.flow.Slice (regularSliceTime full φ t ht))).real
        (φ.slice ⟨t, ht.1⟩ '' C)) :
    ∃ (C : Set U) (a R : ℝ), IsCompact C ∧ 0 < a ∧ 0 < R ∧
      ∀ᶠ i in atTop, MeasurableSet (embed i '' C) ∧
        a ≤ (P.sliceKernel t (seq i)).real (embed i '' C) ∧
        ∀ y ∈ embed i '' C, riemannianEDistOf (P.metric (seq i) t) y (embed i ⟨x, hx⟩) ≤
          ENNReal.ofReal R :=
  (P.regularSliceComparison_of_density full φ t ht x U hx seq hseq embed hdiff hinj hmetric
    w' hwlim hlimit).exists_kernel_core hm
end ClosedPresentation

end RicciFlow.VolumeDichotomy
