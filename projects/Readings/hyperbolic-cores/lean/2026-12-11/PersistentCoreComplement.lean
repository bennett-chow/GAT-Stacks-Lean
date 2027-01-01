/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspBoundaryBD.BallPullback
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.MGLProofC12X
import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusBallVolumeRHB
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MetricCompleteness
import DifferentialGeometry.Geometry.Measure.LocalIsometry
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalVolumeOrder

/-! # The volume left outside the persistent-core charts

Chapter 17, Ricci Flow Stacks Project. This reader file includes the chart density
comparison and model exhaustion used by both volume bounds. Lean 4.35.0-rc3, mathlib c55e6e78,
DifferentialGeometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow
open Integral.Measure Geometry.Riemannian

namespace Surgery.Topology.ObservationTower
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric}

private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩

/-- The carrier observed at a positive time, including the post-surgery
stage when the observation horizon is an event. -/
abbrev positiveTimeStage (T : ObservationTower P g) (t : Ioi (0 : ℝ)) : OrientedThreeStage :=
  let H := T.observe t t.2.le
  H.stage (Fin.last H.eventCount)

/-- The flowing metric divided by the observation time. -/
def rescaledSliceMetric (T : ObservationTower P g) (t : Ioi (0 : ℝ)) :
    (T.positiveTimeStage t).Metric :=
  let H := T.observe t t.2.le
  scaleMetric (t : ℝ)⁻¹ (inv_pos.mpr t.2) (H.stageMetric (Fin.last H.eventCount) t)

/-- Volume of the entire observation in the metric divided by its positive
time, with no choice of a point in a possibly empty stage. -/
def rescaledSliceVolume (T : ObservationTower P g) (t : Ioi (0 : ℝ)) : ℝ :=
  (riemannianVolumeMeasure ThreeModel (T.positiveTimeStage t).Carrier (T.rescaledSliceMetric t)
    univ).toReal

end Surgery.Topology.ObservationTower
end DifferentialGeometry.PDE.RicciFlow
end

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.LongTime
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlowStacksProject
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g} {K : ℕ}

private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩
private local instance (Y : FiniteVolumeHyperbolicModel.{u}) : MeasurableSpace Y.Carrier := borel Y.Carrier
private local instance (Y : FiniteVolumeHyperbolicModel.{u}) : BorelSpace Y.Carrier := ⟨rfl⟩

/-- At positive time the library's post-stage convention and the actual
observed horizon describe exactly the same rescaled Riemannian volume. -/
theorem postMetric_volume_eq_rescaled (T : ObservationTower P g) (t : Ioi (0 : ℝ)) :
    (riemannianVolumeMeasure ThreeModel (postStage T t).Carrier
      (scaleMetric (t : ℝ)⁻¹ (inv_pos.mpr t.2) (postMetric T t)) univ).toReal =
        T.rescaledSliceVolume t := by
  let f (a : {v : ℝ // 0 ≤ v}) : ℝ :=
    let J := T.observe a a.2
    let i := Fin.last J.eventCount
    (riemannianVolumeMeasure ThreeModel (J.stage i).Carrier
      (scaleMetric (t : ℝ)⁻¹ (inv_pos.mpr t.2) (J.stageMetric i a)) univ).toReal
  have h : (⟨max (t : ℝ) 0, le_max_right (t : ℝ) 0⟩ : {v : ℝ // 0 ≤ v}) =
      (⟨(t : ℝ), le_of_lt t.property⟩ : {v : ℝ // 0 ≤ v}) :=
    Subtype.ext (max_eq_left t.2.le)
  calc
    _ = f ⟨max (t : ℝ) 0, le_max_right (t : ℝ) 0⟩ := rfl
    _ = f ⟨(t : ℝ), le_of_lt t.property⟩ := congrArg f h
    _ = _ := rfl

end RicciFlowStacksProject
end

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.LongTime
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace RicciFlowStacksProject
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g} {K : ℕ}

private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩
private local instance (Y : FiniteVolumeHyperbolicModel.{u}) : MeasurableSpace Y.Carrier := borel Y.Carrier
private local instance (Y : FiniteVolumeHyperbolicModel.{u}) : BorelSpace Y.Carrier := ⟨rfl⟩

/-- The density factor from the inverse lower quadratic-form comparison in
dimension three. It tends to one as the metric error goes to zero. -/
def coreDensityFactor (a : ℝ) : ℝ := Real.sqrt (((1 - a)⁻¹) ^ (3 : ℕ))

private theorem persistent_mapBall_injective (C : PersistentHyperbolicCores F K) (i : Fin C.count)
    {t : ℝ} (ht : C.start ≤ t) : Function.Injective (C.mapBall_BD i t ht) := by
  intro x y hxy
  let ex : C.domain i t := ⟨x.val, C.advertised_ball i t ht x.2⟩
  let ey : C.domain i t := ⟨y.val, C.advertised_ball i t ht y.2⟩
  have he : ex = ey := (C.embedding i t ht).isEmbedding.injective hxy
  have hv : ex.val = ey.val := congrArg (fun z : C.domain i t => z.val) he
  exact Subtype.ext hv

/-- A measurable region in an advertised model ball has volume at most the
chart density factor times the volume of its actual transported image. -/
theorem persistent_region_volume_le (C : PersistentHyperbolicCores F K) (i : Fin C.count)
    {t : ℝ} (ht : C.start ≤ t) (ha : C.accuracy t < 1)
    (S : Set (C.model i).Carrier) (hS : MeasurableSet S)
    (hin : S ⊆ (C.ballOpen_BD i t : Set (C.model i).Carrier)) :
    riemannianVolumeMeasure ThreeModel (C.model i).Carrier (C.model i).metric S ≤
      ENNReal.ofReal (coreDensityFactor (C.accuracy t)) *
        riemannianVolumeMeasure ThreeModel (postStage F.observation t).Carrier
          (scaleMetric t⁻¹ (inv_pos.mpr (C.start_pos.trans_le ht)) (postMetric F.observation t))
          (C.map i t ht '' S) := by
  let U := C.ballOpen_BD i t
  let _ : MeasurableSpace U := borel U
  let _ : BorelSpace U := ⟨rfl⟩
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel U.isOpen)
  let b := scaleMetric t⁻¹ (inv_pos.mpr (C.start_pos.trans_le ht)) (postMetric F.observation t)
  let φ := C.mapBall_BD i t ht
  let p := C.pulledMetric_BD i t ht ha
  let A : Set U := Subtype.val ⁻¹' S
  have hA : MeasurableSet A := hS.preimage continuous_subtype_val.measurable
  have hφ (x : U) (v w : TangentSpace ThreeModel x) :
      p.inner x v w = b.inner (φ x) (mfderiv ThreeModel ThreeModel φ x v)
        (mfderiv ThreeModel ThreeModel φ x w) := by
    change _ = t⁻¹ * (postMetric F.observation t).inner (φ x) _ _
    rw [C.pulledMetric_inner_BD, C.mfderiv_mapBall_apply_BD, C.mfderiv_mapBall_apply_BD]
    rfl
  have himg : φ '' A = C.map i t ht '' S := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.val,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hin hx⟩,hx,rfl⟩
  have hvol := Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    p b φ (C.isLocalDiffeomorph_mapBall_BD i t ht ha) (persistent_mapBall_injective C i ht) hφ hA
  rw [himg] at hvol
  have hmodel := Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset
    (C.model i).metric U hS hin
  have hpos : 0 < 1 - C.accuracy t := sub_pos.mpr ha
  have hcomp (x : U) (_ : x ∈ A) (v : TangentSpace ThreeModel x) :
      (C.refMetric_BD i t).inner x v v ≤ (1 - C.accuracy t)⁻¹ * p.inner x v v := by
    rw [inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
    exact (C.pulledMetric_comparison_BD i t ht ha x v).1
  have hcompare := PDE.RicciFlow.Perelman.KappaSolutions.riemannianVolumeMeasure_le_on
    p (C.refMetric_BD i t) hA (inv_pos.mpr hpos) hcomp
  apply le_trans hmodel.symm.le
  simpa only [hvol, finrank_euclideanSpace_fin, coreDensityFactor] using hcompare

/-- All model balls of the same finite radius have pairwise disjoint
images in the one observed metric. The common density factor multiplies
the observed total just once. -/
theorem sum_model_balls_le_scaled_slice (C : PersistentHyperbolicCores F K) (t : Ioi (0 : ℝ))
    (ht : C.start ≤ (t : ℝ)) (ha : C.accuracy t < 1) {R : ℝ}
    (hR : R ≤ (C.accuracy t)⁻¹) :
    ∑ i : Fin C.count, ballVolume (C.model i).metric (C.model i).basepoint R ≤
      ENNReal.ofReal (coreDensityFactor (C.accuracy t) * F.observation.rescaledSliceVolume t) := by
  classical
  let S := fun i : Fin C.count => riemannianBallOf (C.model i).metric (C.model i).basepoint R
  let images := fun i : Fin C.count => C.map i t ht '' S i
  let b := scaleMetric (t : ℝ)⁻¹ (inv_pos.mpr t.2) (postMetric F.observation t)
  let μ := riemannianVolumeMeasure ThreeModel (postStage F.observation t).Carrier b
  let _ : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace b
  have hin (i : Fin C.count) : S i ⊆ (C.ballOpen_BD i t : Set _) := riemannianBallOf_mono _ _ hR
  have hdis : ((Finset.univ : Finset (Fin C.count)) : Set (Fin C.count)).PairwiseDisjoint images := by
    intro i _ j _ hij
    exact (C.disjoint t ht hij).mono
      (image_mono ((hin i).trans (C.advertised_ball i t ht)))
      (image_mono ((hin j).trans (C.advertised_ball j t ht)))
  have hmeas (i : Fin C.count) (_ : i ∈ (Finset.univ : Finset (Fin C.count))) :
      MeasurableSet (images i) := by
    let U := C.ballOpen_BD i t
    let A : Set U := Subtype.val ⁻¹' S i
    have hA : IsOpen A := (isOpen_riemannianBallOf _ _ _).preimage continuous_subtype_val
    have hEq : C.mapBall_BD i t ht '' A = images i := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x.val,hx,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x,hin i hx⟩,hx,rfl⟩
    rw [← hEq]
    exact ((C.isLocalDiffeomorph_mapBall_BD i t ht ha).isOpenMap A hA).measurableSet
  have hsum : ∑ i, μ (images i) ≤ μ univ := by
    rw [← measure_biUnion_finset hdis hmeas]
    exact measure_mono (subset_univ _)
  have htot : μ univ = ENNReal.ofReal (F.observation.rescaledSliceVolume t) := by
    rw [← postMetric_volume_eq_rescaled F.observation t, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  calc
    _ ≤ ∑ i : Fin C.count, ENNReal.ofReal (coreDensityFactor (C.accuracy t)) * μ (images i) := by
      exact Finset.sum_le_sum fun i _ => persistent_region_volume_le C i ht ha (S i)
        (isOpen_riemannianBallOf _ _ _).measurableSet (hin i)
    _ = ENNReal.ofReal (coreDensityFactor (C.accuracy t)) * ∑ i, μ (images i) := by
      rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal (coreDensityFactor (C.accuracy t)) * μ univ := by gcongr
    _ = _ := by rw [htot, ENNReal.ofReal_mul (show 0 ≤ coreDensityFactor _ from Real.sqrt_nonneg _)]


/-- The chart accuracy of the actual persistent family tends to zero as
the positive time of the observation tends to infinity. -/
theorem persistent_accuracy_tendsto_zero (C : PersistentHyperbolicCores F K) :
    Tendsto (fun t : Ioi (0 : ℝ) => C.accuracy t) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop (⟨C.start,C.start_pos⟩ : Ioi (0 : ℝ))] with t ht
    exact ha.trans (C.accuracy_pos t ht)
  · intro b hb
    obtain ⟨B,hB⟩ := C.accuracy_decay b hb
    let T : Ioi (0 : ℝ) := ⟨max C.start B, C.start_pos.trans_le (le_max_left _ _)⟩
    filter_upwards [eventually_ge_atTop T] with t ht
    exact hB t ((le_max_right _ _).trans ht)

/-- At any fixed positive radius the total volume of all the model balls
is bounded by the limiting volume of the rescaled flow. -/
theorem sum_model_balls_le_limit (C : PersistentHyperbolicCores F K) {V : ℝ}
    (h : Tendsto F.observation.rescaledSliceVolume atTop (𝓝 V)) (R : ℝ) :
    ∑ i : Fin C.count, ballVolume (C.model i).metric (C.model i).basepoint R ≤ ENNReal.ofReal V := by
  have hz := persistent_accuracy_tendsto_zero C
  have hfac : Tendsto (fun t : Ioi (0 : ℝ) => coreDensityFactor (C.accuracy t)) atTop (𝓝 1) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hz
    have hi := hsub.inv₀ (by norm_num)
    have hp := hi.pow 3
    simpa only [Function.comp_apply, sub_zero, inv_one, one_pow, Real.sqrt_one, coreDensityFactor] using
      hp.sqrt
  have hlim : Tendsto (fun t : Ioi (0 : ℝ) =>
      ENNReal.ofReal (coreDensityFactor (C.accuracy t) * F.observation.rescaledSliceVolume t))
      atTop (𝓝 (ENNReal.ofReal V)) := by
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (by simpa using hfac.mul h)
  apply ge_of_tendsto hlim
  let A : ℝ := max R 1 + 1
  have hA : 1 < A := by dsimp [A]; linarith [le_max_right R 1]
  have hstart := eventually_ge_atTop (⟨C.start,C.start_pos⟩ : Ioi (0 : ℝ))
  have hsmall := (tendsto_order.mp hz).2 A⁻¹ (inv_pos.mpr (by linarith))
  filter_upwards [hstart, hsmall] with t ht ha
  have hx : A ≤ (C.accuracy t)⁻¹ := (le_inv_comm₀ (by linarith) (C.accuracy_pos t ht)).2 ha.le
  apply sum_model_balls_le_scaled_slice C t ht
  · exact ha.trans (inv_lt_one_of_one_lt₀ hA)
  · exact (show R ≤ A by dsimp [A]; linarith [le_max_left R 1]).trans hx

/-- Integer balls centered at a model's marked point exhaust its true
Riemannian volume. Connectedness gives finite intrinsic distance to the mark. -/
theorem hyperbolic_model_ball_exhaustion (Y : FiniteVolumeHyperbolicModel.{u}) :
    Tendsto (fun n : ℕ => ballVolume Y.metric Y.basepoint n) atTop
      (𝓝 (riemannianVolumeMeasure ThreeModel Y.Carrier Y.metric univ)) := by
  let _ : TopologicalSpace.MetrizableSpace Y.Carrier := Manifold.metrizableSpace ThreeModel Y.Carrier
  let μ := riemannianVolumeMeasure ThreeModel Y.Carrier Y.metric
  let B := fun n : ℕ => riemannianBallOf Y.metric Y.basepoint n
  have hm : Monotone B := fun i j hij => riemannianBallOf_mono _ _ (by exact_mod_cast hij)
  have he : (⋃ n, B n) = univ := by
    apply Set.eq_univ_of_forall
    intro y
    let d := riemannianEDistOf Y.metric Y.basepoint y
    have hd : d ≠ ⊤ := riemannianEDistOf_ne_top_of_preconnected Y.metric _ _
    obtain ⟨n, hn⟩ := exists_nat_gt d.toReal
    apply Set.mem_iUnion.mpr ⟨n, ?_⟩
    change d < ENNReal.ofReal n
    rw [← ENNReal.ofReal_toReal hd]
    exact ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hn) |>.mpr hn
  have h := tendsto_measure_iUnion_atTop (μ := μ) hm
  rwa [he] at h

/-- The total volume of the entire persistent hyperbolic models, including
all their cusp ends, is at most the limiting total rescaled volume of the
same flow. -/
theorem sum_persistent_model_volumes_le (C : PersistentHyperbolicCores F K) {V : ℝ}
    (h : Tendsto F.observation.rescaledSliceVolume atTop (𝓝 V)) :
    ∑ i : Fin C.count, riemannianVolumeMeasure ThreeModel (C.model i).Carrier
      (C.model i).metric univ ≤ ENNReal.ofReal V := by
  exact le_of_tendsto' (tendsto_finsetSum Finset.univ
    (fun i _ => hyperbolic_model_ball_exhaustion (C.model i))) (fun n => sum_model_balls_le_limit C h n)

/-- The two distinct persistent models in the two-observer picture are
both charged to the same limiting rescaled volume. Other cores may occur. -/
theorem two_persistent_model_volumes_le (C : PersistentHyperbolicCores F K)
    (i j : Fin C.count) (hij : i ≠ j) {V : ℝ}
    (h : Tendsto F.observation.rescaledSliceVolume atTop (𝓝 V)) :
    riemannianVolumeMeasure ThreeModel (C.model i).Carrier (C.model i).metric univ +
      riemannianVolumeMeasure ThreeModel (C.model j).Carrier (C.model j).metric univ ≤
      ENNReal.ofReal V := by
  classical
  let m := fun k : Fin C.count =>
    riemannianVolumeMeasure ThreeModel (C.model k).Carrier (C.model k).metric univ
  calc
    m i + m j = ∑ k ∈ ({i, j} : Finset (Fin C.count)), m k := by simp [hij]
    _ ≤ ∑ k : Fin C.count, m k := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ _ := sum_persistent_model_volumes_le C h

/-- A common positive model volume gives an explicit integer bound on
the number of persistent models in this family. -/
theorem persistent_core_count_le_floor (C : PersistentHyperbolicCores F K) {V c : ℝ}
    (h : Tendsto F.observation.rescaledSliceVolume atTop (𝓝 V)) (hc : 0 < c)
    (hfloor : ∀ i : Fin C.count, ENNReal.ofReal c ≤ riemannianVolumeMeasure ThreeModel
      (C.model i).Carrier (C.model i).metric univ) : C.count ≤ ⌊V / c⌋₊ := by
  have hv : 0 ≤ V := ge_of_tendsto h (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
  have hsum := (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin C.count)))
    (fun i _ => hfloor i)).trans (sum_persistent_model_volumes_le C h)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofReal hv] at hreal
  exact (Nat.le_floor_iff (div_nonneg hv hc.le)).2 ((le_div_iff₀ hc).2 hreal)

/-- A single positive constant works for every persistent family of every
such flow. The geometric input producing the constant is the dimension-three
Margulis theorem at sectional curvature −1/4. -/
theorem uniform_persistent_core_count :
    ∃ c : ℝ, 0 < c ∧ ∀ {P : OrientedThreeStage.{u}} {g : P.Metric}
      {F : GC.Interface.RawSurgery P g} {K : ℕ} (C : PersistentHyperbolicCores F K) {V : ℝ},
      Tendsto F.observation.rescaledSliceVolume atTop (𝓝 V) → C.count ≤ ⌊V / c⌋₊ := by
  obtain ⟨a,c,ha,hc,hfloor⟩ := Ch11.External.exists_thick_ball_volume_lower_C12X.{u}
  refine ⟨c, hc, ?_⟩
  intro P g F K C V h
  apply persistent_core_count_le_floor C h hc
  intro i
  obtain ⟨x,hx⟩ := hfloor (C.model i)
  have hself : x ∈ riemannianBallOf (C.model i).metric x a := by
    change riemannianEDistOf _ _ _ < ENNReal.ofReal a
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr ha
  exact (hx x hself).trans (measure_mono (subset_univ _))

end RicciFlowStacksProject
end


set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open GC.LongTime
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace RicciFlowStacksProject
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g} {K : ℕ}

private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩
private local instance (Y : FiniteVolumeHyperbolicModel.{u}) : MeasurableSpace Y.Carrier := borel Y.Carrier
private local instance (Y : FiniteVolumeHyperbolicModel.{u}) : BorelSpace Y.Carrier := ⟨rfl⟩

/-- The actual measure of the observed post-stage, with metric divided by
positive time. This convention includes the output at a surgery event. -/
def rescaledPostMeasure (T : ObservationTower P g) (t : Ioi (0 : ℝ)) : Measure (postStage T t).Carrier :=
  riemannianVolumeMeasure ThreeModel (postStage T t).Carrier
    (scaleMetric (t : ℝ)⁻¹ (inv_pos.mpr t.2) (postMetric T t))

instance (T : ObservationTower P g) (t : Ioi (0 : ℝ)) : IsFiniteMeasure (rescaledPostMeasure T t) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _

/-- The image of the fixed-radius model ball when the chart exists. The
empty-set convention before chart existence does not affect any limit. -/
def persistentBallImage (C : PersistentHyperbolicCores F K) (i : Fin C.count) (R : ℝ)
    (t : Ioi (0 : ℝ)) : Set (postStage F.observation t).Carrier :=
  if ht : C.start ≤ (t : ℝ) then
    C.map i t ht '' riemannianBallOf (C.model i).metric (C.model i).basepoint R
  else ∅

private theorem eventually_chart_controls_radius (C : PersistentHyperbolicCores F K) (R : ℝ) :
    ∀ᶠ t : Ioi (0 : ℝ) in atTop,
      C.start ≤ (t : ℝ) ∧ C.accuracy t < 1 ∧ R ≤ (C.accuracy t)⁻¹ := by
  let A : ℝ := max R 1 + 1
  have hA : 1 < A := by dsimp [A]; linarith [le_max_right R 1]
  have hs := eventually_ge_atTop (⟨C.start,C.start_pos⟩ : Ioi (0 : ℝ))
  have ha := (tendsto_order.mp (persistent_accuracy_tendsto_zero C)).2 A⁻¹ (inv_pos.mpr (by linarith))
  filter_upwards [hs, ha] with t ht h
  have hx : A ≤ (C.accuracy t)⁻¹ := (le_inv_comm₀ (by linarith) (C.accuracy_pos t ht)).2 h.le
  exact ⟨ht, h.trans (inv_lt_one_of_one_lt₀ hA),
    (show R ≤ A by dsimp [A]; linarith [le_max_left R 1]).trans hx⟩

/-- The upper quadratic-form comparison gives a matching upper bound for
the volume of a measurable region's transported image. -/
theorem persistent_region_image_volume_le (C : PersistentHyperbolicCores F K) (i : Fin C.count)
    {t : ℝ} (ht : C.start ≤ t) (ha : C.accuracy t < 1)
    (S : Set (C.model i).Carrier) (hS : MeasurableSet S)
    (hin : S ⊆ (C.ballOpen_BD i t : Set (C.model i).Carrier)) :
    riemannianVolumeMeasure ThreeModel (postStage F.observation t).Carrier
      (scaleMetric t⁻¹ (inv_pos.mpr (C.start_pos.trans_le ht)) (postMetric F.observation t))
      (C.map i t ht '' S) ≤ ENNReal.ofReal (Real.sqrt ((1 + C.accuracy t) ^ (3 : ℕ))) *
        riemannianVolumeMeasure ThreeModel (C.model i).Carrier (C.model i).metric S := by
  let U := C.ballOpen_BD i t
  let _ : MeasurableSpace U := borel U
  let _ : BorelSpace U := ⟨rfl⟩
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel U.isOpen)
  let b := scaleMetric t⁻¹ (inv_pos.mpr (C.start_pos.trans_le ht)) (postMetric F.observation t)
  let φ := C.mapBall_BD i t ht
  let p := C.pulledMetric_BD i t ht ha
  let A : Set U := Subtype.val ⁻¹' S
  have hA : MeasurableSet A := hS.preimage continuous_subtype_val.measurable
  have hφ (x : U) (v w : TangentSpace ThreeModel x) :
      p.inner x v w = b.inner (φ x) (mfderiv ThreeModel ThreeModel φ x v)
        (mfderiv ThreeModel ThreeModel φ x w) := by
    change _ = t⁻¹ * (postMetric F.observation t).inner (φ x) _ _
    rw [C.pulledMetric_inner_BD, C.mfderiv_mapBall_apply_BD, C.mfderiv_mapBall_apply_BD]
    rfl
  have hinj : Function.Injective φ := by
    intro x y hxy
    let ex : C.domain i t := ⟨x.val, C.advertised_ball i t ht x.2⟩
    let ey : C.domain i t := ⟨y.val, C.advertised_ball i t ht y.2⟩
    have he : ex = ey := (C.embedding i t ht).isEmbedding.injective hxy
    exact Subtype.ext (congrArg (fun z : C.domain i t => z.val) he)
  have himg : φ '' A = C.map i t ht '' S := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.val,hx,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hin hx⟩,hx,rfl⟩
  have hvol := Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    p b φ (C.isLocalDiffeomorph_mapBall_BD i t ht ha) hinj hφ hA
  rw [himg] at hvol
  have hmodel := Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset
    (C.model i).metric U hS hin
  have hpos : 0 < 1 + C.accuracy t := by linarith [C.accuracy_pos t ht]
  have hcomp := PDE.RicciFlow.Perelman.KappaSolutions.riemannianVolumeMeasure_le_on
    (C.refMetric_BD i t) p hA hpos (fun x _ v => (C.pulledMetric_comparison_BD i t ht ha x v).2)
  rw [← hmodel]
  simpa only [hvol, finrank_euclideanSpace_fin] using hcomp

private theorem image_volume_tendsto_of_model_balls (C : PersistentHyperbolicCores F K)
    (i : Fin C.count) (R : Ioi (0 : ℝ) → ℝ) {m : ℝ}
    (hmodel : Tendsto (fun t => (ballVolume (C.model i).metric (C.model i).basepoint (R t)).toReal)
      atTop (𝓝 m)) (hchart : ∀ᶠ t : Ioi (0 : ℝ) in atTop,
        C.start ≤ (t : ℝ) ∧ C.accuracy t < 1 ∧ R t ≤ (C.accuracy t)⁻¹) :
    Tendsto (fun t => (rescaledPostMeasure F.observation t).real (persistentBallImage C i (R t) t))
      atTop (𝓝 m) := by
  let M := fun t => (ballVolume (C.model i).metric (C.model i).basepoint (R t)).toReal
  let f := fun t : Ioi (0 : ℝ) => coreDensityFactor (C.accuracy t)
  let h := fun t : Ioi (0 : ℝ) => Real.sqrt ((1 + C.accuracy t) ^ (3 : ℕ))
  have hz := persistent_accuracy_tendsto_zero C
  have hfac : Tendsto f atTop (𝓝 1) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hz
    simpa only [f, coreDensityFactor, sub_zero, inv_one, one_pow, Real.sqrt_one]
      using ((hsub.inv₀ (by norm_num)).pow 3).sqrt
  have hu : Tendsto h atTop (𝓝 1) := by
    have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add hz
    simpa only [h, add_zero, one_pow, Real.sqrt_one] using (hadd.pow 3).sqrt
  have bot : Tendsto (fun t => M t / f t) atTop (𝓝 m) := by
    simpa only [Pi.div_def, div_one] using hmodel.div hfac one_ne_zero
  have top : Tendsto (fun t => h t * M t) atTop (𝓝 m) := by simpa using hu.mul hmodel
  apply bot.squeeze' top
  · filter_upwards [hchart] with t ht
    have hpos : 0 < f t := Real.sqrt_pos.2 (pow_pos (inv_pos.mpr (sub_pos.mpr ht.2.1)) 3)
    apply (div_le_iff₀ hpos).mpr
    let μ := rescaledPostMeasure F.observation t
    let S := riemannianBallOf (C.model i).metric (C.model i).basepoint (R t)
    let A := persistentBallImage C i (R t) t
    have q : ballVolume (C.model i).metric (C.model i).basepoint (R t) ≤ ENNReal.ofReal (f t) * μ A := by
      rw [show A = C.map i t ht.1 '' S from dite_eq_left ht.1]
      exact persistent_region_volume_le C i ht.1 ht.2.1 S (isOpen_riemannianBallOf _ _ _).measurableSet
        (riemannianBallOf_mono _ _ ht.2.2)
    have b := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ A)) q
    change M t ≤ (μ A).toReal * f t
    rw [mul_comm]
    simpa only [M, ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos.le] using b
  · filter_upwards [hchart] with t ht
    let μ := rescaledPostMeasure F.observation t
    let S := riemannianBallOf (C.model i).metric (C.model i).basepoint (R t)
    let A := persistentBallImage C i (R t) t
    have hm : ballVolume (C.model i).metric (C.model i).basepoint (R t) ≠ ⊤ :=
      ne_top_of_le_ne_top (C.model i).finite_volume.ne (measure_mono (subset_univ _))
    have q : μ A ≤ ENNReal.ofReal (h t) * ballVolume (C.model i).metric (C.model i).basepoint (R t) := by
      rw [show A = C.map i t ht.1 '' S from dite_eq_left ht.1]
      exact persistent_region_image_volume_le C i ht.1 ht.2.1 S (isOpen_riemannianBallOf _ _ _).measurableSet
        (riemannianBallOf_mono _ _ ht.2.2)
    have b := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm) q
    change (μ A).toReal ≤ h t * M t
    simpa only [M, ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ h t from Real.sqrt_nonneg _)] using b

/-- The actual rescaled volume of the image of any fixed-radius model
ball tends to its true model volume along all positive observation times. -/
theorem persistent_ball_image_volume_tendsto (C : PersistentHyperbolicCores F K)
    (i : Fin C.count) (R : ℝ) :
    Tendsto (fun t => (rescaledPostMeasure F.observation t).real (persistentBallImage C i R t))
      atTop (𝓝 (ballVolume (C.model i).metric (C.model i).basepoint R).toReal) :=
  image_volume_tendsto_of_model_balls C i (fun _ => R) tendsto_const_nhds (eventually_chart_controls_radius C R)


/-- Rescaled volume outside the union of the persistent model balls of
common radius R at the indicated observation time. -/
def outsidePersistentBalls (C : PersistentHyperbolicCores F K) (R : ℝ) (t : Ioi (0 : ℝ)) : ℝ :=
  (rescaledPostMeasure F.observation t).real (⋃ i, persistentBallImage C i R t)ᶜ

/-- Sum of the real model-ball volumes at radius R. -/
def persistentBallVolumeSum (C : PersistentHyperbolicCores F K) (R : ℝ) : ℝ :=
  ∑ i : Fin C.count, (ballVolume (C.model i).metric (C.model i).basepoint R).toReal

/-- Sum of the full real model volumes, including all cusp ends. -/
def persistentModelVolumeSum (C : PersistentHyperbolicCores F K) : ℝ :=
  ∑ i : Fin C.count, (riemannianVolumeMeasure ThreeModel (C.model i).Carrier
    (C.model i).metric univ).toReal

private theorem measured_core_ball_partition (C : PersistentHyperbolicCores F K) (R : ℝ)
    (t : Ioi (0 : ℝ)) (ht : C.start ≤ (t : ℝ)) (ha : C.accuracy t < 1)
    (hR : R ≤ (C.accuracy t)⁻¹) :
    outsidePersistentBalls C R t = F.observation.rescaledSliceVolume t -
      ∑ i : Fin C.count, (rescaledPostMeasure F.observation t).real (persistentBallImage C i R t) := by
  classical
  let μ := rescaledPostMeasure F.observation t
  let S := fun i : Fin C.count => riemannianBallOf (C.model i).metric (C.model i).basepoint R
  let A := fun i : Fin C.count => persistentBallImage C i R t
  have hmap (i : Fin C.count) : A i = C.map i t ht '' S i := dite_eq_left ht
  have hin (i : Fin C.count) : S i ⊆ (C.ballOpen_BD i t : Set _) := riemannianBallOf_mono _ _ hR
  have hdis : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    rw [hmap, hmap]
    exact (C.disjoint t ht hij).mono (image_mono ((hin i).trans (C.advertised_ball i t ht)))
      (image_mono ((hin j).trans (C.advertised_ball j t ht)))
  have hmeas (i : Fin C.count) : MeasurableSet (A i) := by
    let U := C.ballOpen_BD i t
    let B : Set U := Subtype.val ⁻¹' S i
    have ho : IsOpen B := (isOpen_riemannianBallOf _ _ _).preimage continuous_subtype_val
    have he : C.mapBall_BD i t ht '' B = A i := by
      rw [hmap]
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x.val,hx,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x,hin i hx⟩,hx,rfl⟩
    rw [← he]
    exact ((C.isLocalDiffeomorph_mapBall_BD i t ht ha).isOpenMap B ho).measurableSet
  have hsum := measureReal_iUnion_fintype (μ:=μ) hdis hmeas (fun i => measure_ne_top μ (A i))
  have hcomp := measureReal_add_measureReal_compl (μ:=μ) (MeasurableSet.iUnion hmeas)
  change μ.real (⋃ i, A i)ᶜ = _ - ∑ i, μ.real (A i)
  rw [← hsum, ← postMetric_volume_eq_rescaled F.observation t]
  change _ = μ.real univ - _
  linarith

/-- For each fixed model radius the true volume of the part left outside
the disjoint images converges to the total limit minus the sum of the
model-ball volumes. -/
theorem outside_fixed_balls_tendsto (C : PersistentHyperbolicCores F K) {V : ℝ}
    (h : Tendsto F.observation.rescaledSliceVolume atTop (𝓝 V)) (R : ℝ) :
    Tendsto (outsidePersistentBalls C R) atTop (𝓝 (V - persistentBallVolumeSum C R)) := by
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => persistent_ball_image_volume_tendsto C i R)
  apply (h.sub hsum).congr'
  filter_upwards [eventually_chart_controls_radius C R] with t ht
  exact (measured_core_ball_partition C R t ht.1 ht.2.1 ht.2.2).symm

/-- As integer model radii grow, the preceding limits tend to the deficit
between the limiting slice volume and the sum of the complete model volumes. -/
theorem outside_limits_tendsto_deficit (C : PersistentHyperbolicCores F K) (V : ℝ) :
    Tendsto (fun n : ℕ => V - persistentBallVolumeSum C n) atTop (𝓝 (V - persistentModelVolumeSum C)) := by
  have h (i : Fin C.count) := (ENNReal.tendsto_toReal (C.model i).finite_volume.ne).comp
    (hyperbolic_model_ball_exhaustion (C.model i))
  exact tendsto_const_nhds.sub (tendsto_finsetSum Finset.univ (fun i _ => h i))

/-- Equality in the model-volume budget holds precisely when, for every
positive error, some single fixed model radius leaves less than that much
rescaled volume outside its charts on all sufficiently late slices. -/
theorem full_model_volume_iff_small_complement (C : PersistentHyperbolicCores F K)
    {V : ℝ} (h : Tendsto F.observation.rescaledSliceVolume atTop (𝓝 V)) :
    V = persistentModelVolumeSum C ↔ ∀ ε : ℝ, 0 < ε → ∃ n : ℕ,
      ∀ᶠ t : Ioi (0 : ℝ) in atTop, outsidePersistentBalls C n t < ε := by
  have houter := outside_limits_tendsto_deficit C V
  constructor
  · intro he ε hε
    have hgap : V - persistentModelVolumeSum C < ε := by rw [he,sub_self]; exact hε
    obtain ⟨n,hn⟩ := ((tendsto_order.mp houter).2 ε hgap).exists
    exact ⟨n,(tendsto_order.mp (outside_fixed_balls_tendsto C h n)).2 ε hn⟩
  · intro hex
    have hg : 0 ≤ V - persistentModelVolumeSum C := by
      apply ge_of_tendsto houter
      exact Eventually.of_forall (fun n => ge_of_tendsto (outside_fixed_balls_tendsto C h n)
        (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)))
    by_contra he
    have hp : 0 < V - persistentModelVolumeSum C := lt_of_le_of_ne hg (by intro hn; apply he; linarith)
    obtain ⟨n,hn⟩ := hex ((V - persistentModelVolumeSum C) / 2) (half_pos hp)
    have hnle := le_of_tendsto (outside_fixed_balls_tendsto C h n) (hn.mono (fun _ a => a.le))
    have hfull : persistentBallVolumeSum C n ≤ persistentModelVolumeSum C := by
      apply Finset.sum_le_sum
      intro i _
      exact ENNReal.toReal_mono (C.model i).finite_volume.ne (measure_mono (subset_univ _))
    linarith

private theorem real_ball_volume_tendsto_atTop (Y : FiniteVolumeHyperbolicModel.{u}) :
    Tendsto (fun R : ℝ => (ballVolume Y.metric Y.basepoint R).toReal) atTop
      (𝓝 (riemannianVolumeMeasure ThreeModel Y.Carrier Y.metric univ).toReal) := by
  let μ := riemannianVolumeMeasure ThreeModel Y.Carrier Y.metric
  have hmono : Monotone (fun R : ℝ => (ballVolume Y.metric Y.basepoint R).toReal) := by
    intro a b hab
    apply ENNReal.toReal_mono (ne_top_of_le_ne_top Y.finite_volume.ne (measure_mono (subset_univ _)))
    exact measure_mono (riemannianBallOf_mono _ _ hab)
  have h := (ENNReal.tendsto_toReal Y.finite_volume.ne).comp (hyperbolic_model_ball_exhaustion Y)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨n,hn⟩ := ((tendsto_order.mp h).1 a ha).exists
    filter_upwards [eventually_ge_atTop (n : ℝ)] with R hR
    exact hn.trans_le (hmono hR)
  · intro b hb
    exact Eventually.of_forall (fun R => (ENNReal.toReal_mono Y.finite_volume.ne
      (show ballVolume Y.metric Y.basepoint R ≤ μ univ from measure_mono (subset_univ _))).trans_lt hb)

/-- The changing radius supplied in the persistent charts tends to infinity
with the observation time. -/
theorem advertised_radius_tendsto_atTop (C : PersistentHyperbolicCores F K) :
    Tendsto (fun t : Ioi (0 : ℝ) => (C.accuracy t)⁻¹) atTop atTop :=
  tendsto_atTop.mpr (fun R => (eventually_chart_controls_radius C R).mono (fun _ ht => ht.2.2))

/-- The single growing ball advertised by a persistent chart already
recovers the entire model's volume along the late-time flow. -/
theorem advertised_image_volume_tendsto (C : PersistentHyperbolicCores F K) (i : Fin C.count) :
    Tendsto (fun t => (rescaledPostMeasure F.observation t).real
      (persistentBallImage C i (C.accuracy t)⁻¹ t)) atTop
      (𝓝 (riemannianVolumeMeasure ThreeModel (C.model i).Carrier (C.model i).metric univ).toReal) := by
  apply image_volume_tendsto_of_model_balls C i
    (fun t => (C.accuracy t)⁻¹) ((real_ball_volume_tendsto_atTop _).comp (advertised_radius_tendsto_atTop C))
  filter_upwards [eventually_chart_controls_radius C 0] with t ht
  exact ⟨ht.1,ht.2.1,le_rfl⟩

/-- Without interchanging any limits, the volume outside the actual
advertised balls of radius 1/α(t) converges to the full deficit. -/
theorem advertised_complement_tendsto_deficit (C : PersistentHyperbolicCores F K) {V : ℝ}
    (h : Tendsto F.observation.rescaledSliceVolume atTop (𝓝 V)) :
    Tendsto (fun t : Ioi (0 : ℝ) => outsidePersistentBalls C (C.accuracy t)⁻¹ t)
      atTop (𝓝 (V - persistentModelVolumeSum C)) := by
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => advertised_image_volume_tendsto C i)
  apply (h.sub hsum).congr'
  filter_upwards [eventually_chart_controls_radius C 0] with t ht
  exact (measured_core_ball_partition C (C.accuracy t)⁻¹ t ht.1 ht.2.1 le_rfl).symm

/-- A finite cover of the actual complement by balls with controlled
relative volumes bounds its total volume by w times the sum of the cubed
radii. The radii and centers may differ from ball to ball. -/
theorem outside_volume_le_of_ball_cover (C : PersistentHyperbolicCores F K) (R : ℝ)
    (t : Ioi (0 : ℝ)) (k : ℕ) (x : Fin k → (postStage F.observation t).Carrier)
    (r : Fin k → ℝ) (w : ℝ)
    (cover : (⋃ i, persistentBallImage C i R t)ᶜ ⊆ ⋃ j, riemannianBallOf
      (scaleMetric (t : ℝ)⁻¹ (inv_pos.mpr t.2) (postMetric F.observation t)) (x j) (r j))
    (small : ∀ j, (ballVolume (scaleMetric (t : ℝ)⁻¹ (inv_pos.mpr t.2) (postMetric F.observation t))
      (x j) (r j)).toReal ≤ w * r j ^ 3) : outsidePersistentBalls C R t ≤ w * ∑ j, r j ^ 3 := by
  let g := scaleMetric (t : ℝ)⁻¹ (inv_pos.mpr t.2) (postMetric F.observation t)
  let μ := rescaledPostMeasure F.observation t
  let B := fun j => riemannianBallOf g (x j) (r j)
  calc
    _ ≤ μ.real (⋃ j, B j) := measureReal_mono cover
    _ ≤ ∑ j, μ.real (B j) := measureReal_iUnion_fintype_le B
    _ ≤ ∑ j, w * r j ^ 3 := Finset.sum_le_sum fun i _ => small i
    _ = _ := (Finset.mul_sum ..).symm

end RicciFlowStacksProject
end
#print axioms RicciFlowStacksProject.persistent_region_image_volume_le
#print axioms RicciFlowStacksProject.persistent_ball_image_volume_tendsto
#print axioms RicciFlowStacksProject.outside_fixed_balls_tendsto
#print axioms RicciFlowStacksProject.outside_limits_tendsto_deficit
#print axioms RicciFlowStacksProject.full_model_volume_iff_small_complement
#print axioms RicciFlowStacksProject.advertised_radius_tendsto_atTop
#print axioms RicciFlowStacksProject.advertised_image_volume_tendsto
#print axioms RicciFlowStacksProject.advertised_complement_tendsto_deficit
#print axioms RicciFlowStacksProject.outside_volume_le_of_ball_cover

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ENNReal BigOperators

namespace RicciFlow.Geometrization.StationaryTorus
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, E3)
private local instance (Λ : TorusPeriods_FXC1) : MeasurableSpace (Tor_FXC1 Λ) := borel _
private local instance (Λ : TorusPeriods_FXC1) : BorelSpace (Tor_FXC1 Λ) := ⟨rfl⟩

/-- Smaller embedded coordinate boxes exhaust the volume of a fundamental
cell. A ball covering the compact quotient supplies the matching upper
bound. This computes its actual Riemannian volume measure. -/
theorem volume_lattice_torus (Λ : TorusPeriods_FXC1) :
    (riemannianVolumeMeasure I3 (Tor_FXC1 Λ) (torMetric_FXC1 Λ) univ).toReal =
      Λ.L 0 * Λ.L 1 * Λ.L 2 := by
  let _ := torMS_FXC1 Λ
  let μ := riemannianVolumeMeasure I3 (Tor_FXC1 Λ) (torMetric_FXC1 Λ)
  have : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  let p := torPi_FXC1 Λ (0 : E3)
  apply le_antisymm
  · obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball p).mp
      (isCompact_univ.isBounded : Bornology.IsBounded (Set.univ : Set (Tor_FXC1 Λ)))
    have hrpos : 0 < r := by simpa using hr (mem_univ p)
    have hball : riemannianBallOf (torMetric_FXC1 Λ) p r = univ := by
      apply Set.eq_univ_of_forall
      intro y
      change riemannianEDistOf (torMetric_FXC1 Λ) p y < ENNReal.ofReal r
      rw [torMS_hmetric_FXC1 Λ]
      exact (ENNReal.ofReal_lt_ofReal_iff hrpos).mpr (Metric.mem_ball'.mp (hr (mem_univ y)))
    have h := ballVolume_torMetric_toReal_le_total_RHB Λ p r
    change (μ (riemannianBallOf (torMetric_FXC1 Λ) p r)).toReal ≤ _ at h
    rwa [hball] at h
  · have hconv : Tendsto (fun a : ℝ => (a * Λ.L 0) * (a * Λ.L 1) * (a * Λ.L 2))
        (𝓝[<] 1) (𝓝 (Λ.L 0 * Λ.L 1 * Λ.L 2)) := by
      have h : Continuous (fun a : ℝ => (a * Λ.L 0) * (a * Λ.L 1) * (a * Λ.L 2)) := by
        fun_prop
      simpa using (h.continuousAt (x := (1 : ℝ))).continuousWithinAt.tendsto
    apply le_of_tendsto hconv
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with a ha
    let sides := fun i : Fin 3 => a * Λ.L i
    let b := sides 0 ^ 2 + sides 1 ^ 2 + sides 2 ^ 2
    have hb : 0 ≤ b := by dsimp [b]; positivity
    let r := Real.sqrt b + 1
    have hr : 0 < r := by dsimp [r]; positivity
    have hsize : b < 4 * r ^ 2 := by dsimp [r]; nlinarith [Real.sq_sqrt hb, Real.sqrt_nonneg b]
    have hs (i : Fin 3) : 0 ≤ sides i := mul_nonneg ha.1.le (Λ.pos i).le
    have hside := ballVolume_torMetric_ge_box_RHB Λ (0 : E3) sides hs
      (fun i => mul_lt_of_lt_one_left (Λ.pos i) ha.2) hr hsize
    have hbound : ENNReal.ofReal (sides 0 * sides 1 * sides 2) ≤ μ univ :=
      hside.trans (measure_mono (subset_univ _))
    have hreal := ENNReal.toReal_mono (measure_ne_top μ univ) hbound
    rwa [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (hs 0) (hs 1)) (hs 2))] at hreal

/-- Rectangular periods 1, L, 1/L. All the resulting flat tori have volume one. -/
def unitVolumePeriods (L : Ioi (0 : ℝ)) : TorusPeriods_FXC1 where
  L := ![1, (L : ℝ), (L : ℝ)⁻¹]
  pos := by
    have hL : 0 < (L : ℝ) := L.2
    intro i
    fin_cases i
    · exact zero_lt_one
    · exact hL
    · exact inv_pos.mpr hL

/-- The lattice quotient's total Riemannian volume stays exactly one. -/
theorem elongated_torus_volume (L : Ioi (0 : ℝ)) :
    (riemannianVolumeMeasure I3 (Tor_FXC1 (unitVolumePeriods L))
      (torMetric_FXC1 (unitVolumePeriods L)) univ).toReal = 1 := by
  rw [volume_lattice_torus]
  have hn : (L : ℝ) ≠ 0 := ne_of_gt L.2
  simp [unitVolumePeriods, hn]

/-- Every ball of radius r has volume at most 4r²/L. This upper bound is
uniform in the center, even while the total volume stays fixed. -/
theorem elongated_torus_ball_volume_le (L : Ioi (0 : ℝ)) {r : ℝ} (hr : 0 < r)
    (p : Tor_FXC1 (unitVolumePeriods L)) :
    (ballVolume (torMetric_FXC1 (unitVolumePeriods L)) p r).toReal ≤ 4 * r ^ 2 / (L : ℝ) := by
  simpa [unitVolumePeriods, div_eq_mul_inv] using
    ballVolume_torMetric_toReal_le_slab_RHB (unitVolumePeriods L) p hr

/-- At each fixed positive radius, relative ball volumes go to zero
uniformly in the center as L → ∞, while every torus has volume one. -/
theorem unit_total_volume_with_uniformly_small_balls {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    ∀ᶠ L : Ioi (0 : ℝ) in atTop,
      (riemannianVolumeMeasure I3 (Tor_FXC1 (unitVolumePeriods L))
        (torMetric_FXC1 (unitVolumePeriods L)) univ).toReal = 1 ∧
      ∀ p, (ballVolume (torMetric_FXC1 (unitVolumePeriods L)) p r).toReal < ε * r ^ 3 := by
  let B := (4 * r ^ 2) / (ε * r ^ 3)
  let L₀ : Ioi (0 : ℝ) := ⟨B+1, by change 0 < B + 1; dsimp [B]; positivity⟩
  filter_upwards [eventually_ge_atTop L₀] with L hL
  refine ⟨elongated_torus_volume L, fun p => (elongated_torus_ball_volume_le L hr p).trans_lt ?_⟩
  have hB : B < (L : ℝ) := (lt_add_one B).trans_le hL
  apply (div_lt_iff₀ L.2).2
  have hs := (div_lt_iff₀ (show 0 < ε * r ^ 3 by positivity)).1 hB
  simpa only [mul_comm] using hs

/-- Covering the whole rectangular torus by k unit balls costs at least
L/4 balls. This is the missing global count in a local small-volume test. -/
theorem elongated_torus_cover_count (L : Ioi (0 : ℝ)) (k : ℕ)
    (centers : Fin k → Tor_FXC1 (unitVolumePeriods L))
    (cover : (⋃ i, riemannianBallOf (torMetric_FXC1 (unitVolumePeriods L)) (centers i) 1) = univ) :
    (L : ℝ) / 4 ≤ k := by
  let g := torMetric_FXC1 (unitVolumePeriods L)
  let μ := riemannianVolumeMeasure I3 (Tor_FXC1 (unitVolumePeriods L)) g
  let B := fun i => riemannianBallOf g (centers i) 1
  have h : μ.real univ ≤ ∑ i : Fin k, μ.real (B i) := by
    rw [← cover]
    exact measureReal_iUnion_fintype_le (μ:=μ) B
  have hsum : ∑ i : Fin k, μ.real (B i) ≤ ∑ _i : Fin k, (4 / (L : ℝ)) := by
    apply Finset.sum_le_sum
    intro i _
    change (ballVolume (torMetric_FXC1 (unitVolumePeriods L)) (centers i) 1).toReal ≤ _
    simpa using elongated_torus_ball_volume_le L (r:=1) zero_lt_one (centers i)
  have hu : μ.real univ = 1 := elongated_torus_volume L
  rw [hu] at h
  have hb := h.trans hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc] at hb
  have hL := (le_div_iff₀ L.2).1 hb
  linarith

end RicciFlow.Geometrization.StationaryTorus
end
#print axioms RicciFlow.Geometrization.StationaryTorus.elongated_torus_volume
#print axioms RicciFlow.Geometrization.StationaryTorus.elongated_torus_ball_volume_le
#print axioms RicciFlow.Geometrization.StationaryTorus.unit_total_volume_with_uniformly_small_balls
#print axioms RicciFlow.Geometrization.StationaryTorus.elongated_torus_cover_count
