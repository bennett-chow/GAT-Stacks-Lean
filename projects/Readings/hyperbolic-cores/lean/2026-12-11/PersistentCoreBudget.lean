/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspBoundaryBD.BallPullback
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.MGLProofC12X
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MetricCompleteness
import DifferentialGeometry.Geometry.Measure.LocalIsometry
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalVolumeOrder

/-! # Counting the complete persistent hyperbolic models

Chapter 17, Ricci Flow Stacks Project. Lean 4.35.0-rc3, mathlib c55e6e78,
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
#print axioms RicciFlowStacksProject.persistent_region_volume_le
#print axioms RicciFlowStacksProject.sum_model_balls_le_scaled_slice

#print axioms RicciFlowStacksProject.persistent_accuracy_tendsto_zero
#print axioms RicciFlowStacksProject.sum_model_balls_le_limit
#print axioms RicciFlowStacksProject.hyperbolic_model_ball_exhaustion
#print axioms RicciFlowStacksProject.sum_persistent_model_volumes_le
#print axioms RicciFlowStacksProject.two_persistent_model_volumes_le
#print axioms RicciFlowStacksProject.persistent_core_count_le_floor
#print axioms RicciFlowStacksProject.uniform_persistent_core_count
