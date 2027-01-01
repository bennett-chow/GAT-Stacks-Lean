/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoherentHomothetiesOnPrescribedAtlas
import RicciFlow.VolumeDichotomy.TangentRetainedRegularity

/-! # The prescribed metric action on the actual negative-time tangent slices -/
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
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- Extend the regular characteristic maps to the complete slices in the time
domain of the actual tangent. The physical metric scales by the ratio of the ages
and the completed distance by the ratio of their square roots. -/
theorem original_complete_tangent_slice_maps_of_regular_metric_scaling
    (full : Q.times = Iic 0) (dim : Module.finrank ℝ E = 4) (pole : Q.HasSingletonSlice 0)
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
    let τ (s : Iio (0 : ℝ)) : Q.times := ⟨s,full.ge (mem_Iic.mpr s.2.le)⟩
    let V (s : Iio (0 : ℝ)) := P.originalAtlasSliceDomain σ K s 4
    let g (s : Iio (0 : ℝ)) := (SliceManifold.metric F s 4).restrictOpen (V s)
    let e (s : Iio (0 : ℝ)) (x : V s) : Q.flow.Slice (τ s) :=
      SliceManifold.toSlice (F := F) (show (s : ℝ) ∈ (P.originalOpenPairs none).times from
        ⟨s.2,(τ s).2⟩) x.val
    (∀ s : Iio (0 : ℝ), (Q.conjugate.probability (τ s) : Measure _) (range (e s)) = 1) →
    ∀ (D : (s t : Iio (0 : ℝ)) → (V s) ≃ₘ⟮𝓡 4, 𝓡 4⟯ (V t)),
      (∀ s t, Diffeomorph.pullbackMetricCross (g t) (D s t) =
        scaleMetric ((-(t : ℝ)) / (-(s : ℝ))) (div_pos (neg_pos.mpr t.2) (neg_pos.mpr s.2))
          (g s)) →
      (∀ r s t x, D s t (D r s x) = D r t x) →
      let T := Q.times ∩ Iio (0 : ℝ)
      let a (s : T) : Iio (0 : ℝ) := ⟨s,s.2.2⟩
      let R := tangentNegativeFlow Q
      ∃ Φ : (s t : T) → R.Slice s ≃ R.Slice t,
        (∀ s t x, Φ s t (e (a s) x) = e (a t) (D (a s) (a t) x)) ∧
        (∀ s t x y, dist (Φ s t x) (Φ s t y) =
          ((solitonScale t : ℝ) / solitonScale s) * dist x y) ∧
        (∀ r s t x, Φ s t (Φ r s x) = Φ r t x) ∧
        (∀ s x, Φ s s x = x) ∧ ∀ s t, (Φ s t).symm = Φ t s := by
  intro F τ V g e mass D metric comp T a R
  let c (s t : Iio (0 : ℝ)) := solitonScale t / solitonScale s
  have pos (s t) : 0 < c s t := div_pos (solitonScale_pos t.2) (solitonScale_pos s.2)
  have scale (s : Iio (0 : ℝ)) : (solitonScale s : ℝ)^2 = -(s : ℝ) := by
    rw [solitonScale,← NNReal.coe_pow,NNReal.sq_sqrt,
      Real.toNNReal_of_nonneg (neg_nonneg.mpr s.2.le)]
    rfl
  obtain ⟨Φ,hit,distances,compose,diagonal,inverse⟩ :=
    P.original_coherent_homotheties_on_prescribed_atlas full dim pole conc future h17 hthree
      σ mono K stable cover mass D c pos (fun s t => by
        simpa only [c,NNReal.coe_div,div_pow,scale] using metric s t) comp
  exact ⟨fun s t => Φ (a s) (a t),fun s t => hit (a s) (a t),
    fun s t => distances (a s) (a t),fun r s t => compose (a r) (a s) (a t),
    fun s => diagonal (a s),fun s t => inverse (a s) (a t)⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
