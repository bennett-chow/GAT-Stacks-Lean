/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentHomothetyFromDenseSlice
import RicciFlow.VolumeDichotomy.ClosedOriginalIntrinsicDistanceOnStableAtlas
import DifferentialGeometry.Geometry.Metric.DistancePullback

/-! # Complete slice maps from regular characteristics on the selected full-mass atlas -/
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

/-- One original full-mass atlas works at all times. Any distance-scaling regular
characteristic diffeomorphism on it has a unique continuous action on every point of the
two complete slices. Its image contains the whole second slice, including singular points. -/
theorem exists_original_full_mass_atlas_extending_regular_homotheties
    (full : Q.times = Iic h) (dim : Module.finrank ℝ E = 4) (pole : Q.HasSingletonSlice h)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (future : Q.flow.IsFutureContinuous)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N) :
    ∃ (σ : ℕ → ℕ) (_ : StrictMono σ) (ι : Type) (_ : Countable ι)
      (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅),
      (∀ i j, TransitionsTendstoId (K i) (K j)) ∧ (∀ i j, HeatKernelPairTendsto (K i) (K j)) ∧
      (∀ i, TimewiseTendsto (K i)) ∧
      let τ (s : Iio h) : Q.times := ⟨s,full.ge (mem_Iic.mpr s.2.le)⟩
      let F := (P.originalOpenPairs none).flow
      let V (s : Iio h) := P.originalAtlasSliceDomain σ K s 4
      let g (s : Iio h) := (SliceManifold.metric F s 4).restrictOpen (V s)
      let e (s : Iio h) (x : V s) : Q.flow.Slice (τ s) :=
        SliceManifold.toSlice (F := F) (show (s : ℝ) ∈ (P.originalOpenPairs none).times from
          ⟨s.2,(τ s).2⟩) x.val
      (∀ s, DenseRange (e s) ∧ (Q.conjugate.probability (τ s) : Measure _) (range (e s)) = 1 ∧
        ∀ t : Q.times, ∀ hst : τ s < t, ∀ p, Q.flow.kernel (τ s) t hst.le p (range (e s)) = 1) ∧
      ∀ (s t : Iio h) (c : ℝ≥0) (hc : 0 < c) (D : (V s) ≃ₘ⟮𝓡 4, 𝓡 4⟯ (V t)),
        Diffeomorph.pullbackMetricCross (g t) D =
          scaleMetric ((c : ℝ)^2) (sq_pos_of_pos (NNReal.coe_pos.mpr hc)) (g s) →
        ∃ ψ : Q.flow.Slice (τ s) → Q.flow.Slice (τ t), (∀ p, ψ (e s p) = e t (D p)) ∧
          (∀ x y, dist (ψ x) (ψ y) = c * dist x y) ∧ Surjective ψ ∧
          ∀ G, Continuous G → (∀ p, G (e s p) = e t (D p)) → G = ψ := by
  obtain ⟨σ,hσ,ι,cnt,K,tr,hk,tw,all⟩ :=
    P.exists_original_isometric_atlas_of_full_heat_mass full dim pole conc future h17 hthree
  refine ⟨σ,hσ,ι,cnt,K,tr,hk,tw,?_⟩
  intro τ F V g e
  refine ⟨fun s => ⟨(all s).1,(all s).2.2⟩,?_⟩
  intro s t c hc D metric
  have dense : DenseRange (fun x => e t (D x)) := by
    change Dense (range ((e t) ∘ D))
    have sur : Surjective (D : (V s) → V t) := D.surjective
    rw [sur.range_comp]
    exact (all t).1
  apply exists_unique_homothety_of_dense_slice_maps (e s) (fun x => e t (D x)) (all s).1 dense hc
  intro a b
  have eqn : edist (e t (D a)) (e t (D b)) = ENNReal.ofReal (c : ℝ) * edist (e s a) (e s b) := by
    have dt : riemannianEDistOf (g t) (D a) (D b) = edist (e t (D a)) (e t (D b)) :=
      (all t).2.1 (D a) (D b)
    have ds : riemannianEDistOf (g s) a b = edist (e s a) (e s b) := (all s).2.1 a b
    rw [← dt,← edistOf_pullbackMetricCross (g t) D,metric,edistOf_scale,
      Real.sqrt_sq c.coe_nonneg,ds]
  simpa only [edist_dist,ENNReal.toReal_ofReal dist_nonneg,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal c.coe_nonneg]
    using congrArg ENNReal.toReal eqn

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
