/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentHomothetyFromDenseSlice
import RicciFlow.VolumeDichotomy.ClosedOriginalIntrinsicDistanceOnStableAtlas
import DifferentialGeometry.Geometry.Metric.DistancePullback

/-! # Coherent homotheties on the completed slices of the prescribed stable atlas -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature Bamler Bamler.SmoothFlow Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A coherent family of regular homotheties on a prescribed stable atlas extends
to actual bijections of every pair of complete metric slices. Their composition and
inverse laws hold at every point, including all singular points. -/
theorem original_coherent_homotheties_on_prescribed_atlas
    (full : Q.times = Iic h) (dim : Module.finrank ℝ E = 4) (pole : Q.HasSingletonSlice h)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (future : Q.flow.IsFutureContinuous)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (σ : ℕ → ℕ) (mono : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
      P.originalSelectedSmoothLocus full (dim.symm ▸ conc) (σ ∘ κ) =
        P.originalSelectedSmoothLocus full (dim.symm ▸ conc) σ)
    (cover : ∀ z ∈ P.originalSelectedSmoothLocus full (dim.symm ▸ conc) σ,
      ∃ j, ∃ y : (K j).lim.Carrier, ∃ ht : (z.time : ℝ) ∈ interior (K j).lim.times,
        (K j).lim.toSpaceTime (y,⟨_,interior_subset ht⟩) = z) :
    let F := (P.originalOpenPairs none).flow
    let τ (s : Iio h) : Q.times := ⟨s,full.ge (mem_Iic.mpr s.2.le)⟩
    let V (s : Iio h) := P.originalAtlasSliceDomain σ K s 4
    let g (s : Iio h) := (SliceManifold.metric F s 4).restrictOpen (V s)
    let e (s : Iio h) (x : V s) : Q.flow.Slice (τ s) :=
      SliceManifold.toSlice (F := F) (show (s : ℝ) ∈ (P.originalOpenPairs none).times from
        ⟨s.2,(τ s).2⟩) x.val
    (∀ s : Iio h, (Q.conjugate.probability (τ s) : Measure _) (range (e s)) = 1) →
    ∀ (D : (s t : Iio h) → (V s) ≃ₘ⟮𝓡 4, 𝓡 4⟯ (V t)) (c : Iio h → Iio h → ℝ≥0)
      (pos : ∀ s t, 0 < c s t),
      (∀ s t, Diffeomorph.pullbackMetricCross (g t) (D s t) =
        scaleMetric ((c s t : ℝ)^2) (sq_pos_of_pos (NNReal.coe_pos.mpr (pos s t))) (g s)) →
      (∀ r s t x, D s t (D r s x) = D r t x) →
      ∃ Φ : (s t : Iio h) → Q.flow.Slice (τ s) ≃ Q.flow.Slice (τ t),
        (∀ s t x, Φ s t (e s x) = e t (D s t x)) ∧
        (∀ s t x y, dist (Φ s t x) (Φ s t y) = c s t * dist x y) ∧
        (∀ r s t x, Φ s t (Φ r s x) = Φ r t x) ∧
        (∀ s x, Φ s s x = x) ∧ ∀ s t, (Φ s t).symm = Φ t s := by
  classical
  intro F τ V g e mass D c pos metric comp
  let ord := (P.original_strict_past_setting full (dim.symm ▸ conc)).ordConnected_times none
  let non := P.originalOpenPairs_nontrivial full none
  let (s : Iio h) : SecondCountableTopology (SliceManifold F s 4) :=
    SliceManifold.secondCountableTopology ord non
  let (s : Iio h) : LocallyCompactSpace (V s) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) (V s)
  have unions (s : Iio h) := P.original_atlas_slice_range σ K
    (⟨s,s.2,(τ s).2⟩ : (P.originalOpenPairs none).times) dim
  have intrinsic := P.original_intrinsic_distance_on_stable_atlas full dim pole conc h17 hthree
    σ mono K stable cover (by
      intro s
      let μ : Measure (Q.flow.Slice (τ s)) := Q.conjugate.probability (τ s)
      exact (congrArg μ (unions s)).symm.trans (mass s))
  have dense (s : Iio h) : DenseRange (e s) := by
    let μ : Measure (Q.flow.Slice (τ s)) := Q.conjugate.probability (τ s)
    let : IsProbabilityMeasure μ := (Q.conjugate.probability (τ s)).property
    let : μ.IsOpenPosMeasure :=
      (Measure.isOpenPosMeasure_iff_support_eq_univ _).mpr (Q.fullSupport (τ s))
    have op : IsOpen (range (e s)) :=
      ((SliceManifold.isOpenEmbedding_toSlice_of_ne_zero (F := F)
        (show (s : ℝ) ∈ (P.originalOpenPairs none).times from ⟨s.2,(τ s).2⟩)
        (by decide : 4 ≠ 0)).comp (V s).isOpenEmbedding').isOpen_range
    exact μ.dense_of_ae ((mem_ae_iff_prob_eq_one (s := range (e s)) op.measurableSet).mpr (mass s))
  have extend (s t : Iio h) := exists_unique_homothety_of_dense_slice_maps (e s)
    (fun x => e t (D s t x)) (dense s) (by
      change Dense (range (e t ∘ (D s t)))
      have sur : Surjective (D s t : V s → V t) := (D s t).surjective
      rw [sur.range_comp]
      exact dense t) (pos s t) (by
        intro x y
        have dt : riemannianEDistOf (g t) (D s t x) (D s t y) =
            edist (e t (D s t x)) (e t (D s t y)) := intrinsic t (future _) _ _
        have ds : riemannianEDistOf (g s) x y = edist (e s x) (e s y) :=
          intrinsic s (future _) x y
        have rel : edist (e t (D s t x)) (e t (D s t y)) =
            ENNReal.ofReal (c s t : ℝ) * edist (e s x) (e s y) := by
          rw [← dt,← edistOf_pullbackMetricCross (g t) (D s t),metric,edistOf_scale,
            Real.sqrt_sq (c s t).coe_nonneg,ds]
        simpa only [edist_dist,ENNReal.toReal_ofReal dist_nonneg,ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (c s t).coe_nonneg] using congrArg ENNReal.toReal rel)
  choose ψ agree scale _ unique using extend
  have continuous (s t) : Continuous (ψ s t) :=
    (LipschitzWith.of_dist_le_mul (K := c s t) fun x y => (scale s t x y).le).continuous
  have compose (r s t) : ψ s t ∘ ψ r s = ψ r t :=
    unique r t _ ((continuous s t).comp (continuous r s)) fun x => by
      simp only [Function.comp_apply,agree,comp]
  have diag (s : Iio h) : id = ψ s s := unique s s _ continuous_id fun x => by
    have fixed : D s s x = x := (D s s).injective (comp s s s x)
    rw [fixed,id_eq]
  let Φ (s t : Iio h) : Q.flow.Slice (τ s) ≃ Q.flow.Slice (τ t) :=
    { toFun := ψ s t
      invFun := ψ t s
      left_inv := fun x => congrFun ((compose s t s).trans (diag s).symm) x
      right_inv := fun x => congrFun ((compose t s t).trans (diag t).symm) x }
  exact ⟨Φ,agree,scale,fun r s t x => congrFun (compose r s t) x,
    fun s x => congrFun (diag s).symm x,fun _ _ => Equiv.ext fun _ => rfl⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
