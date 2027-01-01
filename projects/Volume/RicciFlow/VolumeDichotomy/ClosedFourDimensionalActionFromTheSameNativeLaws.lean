/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCompletedSliceActionFromPrescribedNativeLaws

/-! # The complete action for the literal four-dimensional canonical characteristic -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry RicciFlow.Geometry MeasureTheory
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The completed metric action at a specified native dimension. The metric, time fibers,
characteristic, and common sample laws are quantified together, before any data are chosen. -/
def HasCompletedActionFromNativeCommonLaws
    (full : Q.times = Iic 0) (σ : ℕ → ℕ) {ι : Type}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (W : ℝ) (n : ℕ) : Prop :=
  ∀ (concentration : Q.flow.IsHConcentrated (bamlerHn n)),
    let R := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
    let ord : R.times.OrdConnected :=
      (show R.times = Iio (0 : ℝ) from
        inter_eq_left.mpr (Iio_subset_Iic_self.trans full.ge)).symm ▸ ordConnected_Iio
    let A : Set R.flow.RegularChart := range fun j => (K j).lim
    let X := CoveredRegularSpacetime R.flow A n
    let J := coveredSpacetimeModel n
    let c : R.flow.IsHConcentrated (bamlerHn n) :=
      IsHConcentrated.restrict Q.flow concentration inter_subset_right
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
    let F := coveredDistinguishedPotential R ord A n W
    let V (s : Iio (0 : ℝ)) : Opens (SliceManifold R.flow s n) :=
      P.originalAtlasSliceDomain σ K s n
    (∀ (s t : R.times) (before : s < t) (y : R.flow.Slice t),
      R.flow.kernel s t before.le y (⋃ j : {i // (s : ℝ) ∈ interior (K i).lim.times},
        range ((K j.val).lim.slice ⟨s,interior_subset j.property⟩)) = 1) →
    (∀ s : R.times, (R.conjugate.probability s : Measure _)
      (range fun x : V ⟨s,s.2.1⟩ => SliceManifold.toSlice (F := R.flow) s.2 x.val) = 1) →
    ∀ (G : SmoothRiemannianMetric J X), CoveredSpacetime.HasTimeProductMetric G →
      let Z := CoveredSpacetime.characteristic G F
      ∀ (e : (s : Iio (0 : ℝ)) → V s → X)
        (_ : ∀ s, Topology.IsClosedEmbedding (e s))
        (_ : ∀ s z, CoveredRegularSpacetime.nativePoint (e s z) = (z.val : R.flow.regularPart))
        (_ : ∀ s,range (e s) = {z | CoveredSpacetime.clock z = s}),
        let Vr (a : R.times) : Opens (SliceManifold R.flow a n) :=
          P.originalAtlasSliceDomain σ K a n
        let er (a : R.times) : Vr a → X := e ⟨a,a.property.1⟩
        (∀ a b : R.times, HasPrescribedNativeMaximalCommonLaw R n Vr er Z a b) →
        let T := Q.times ∩ Iio (0 : ℝ)
        let past (s : T) : Iio (0 : ℝ) := ⟨s,s.2.2⟩
        let native (s : T) (v : V (past s)) : (tangentNegativeFlow Q).Slice s :=
          SliceManifold.toSlice (F := R.flow) (show (s : ℝ) ∈ R.times from ⟨s.2.2,s.2.1⟩) v.val
        ∃ (D : (s t : Iio (0 : ℝ)) → V s ≃ₘ⟮𝓡 n,𝓡 n⟯ V t)
          (Φ : (s t : T) → (tangentNegativeFlow Q).Slice s ≃ (tangentNegativeFlow Q).Slice t),
          (∀ s t x, e t (D s t x) = maximalIntegralCurve Z (e s x) ((t : ℝ) - s)) ∧
          (∀ r s t x, D s t (D r s x) = D r t x) ∧
          (∀ s t : Iio (0 : ℝ), Diffeomorph.pullbackMetricCross
            ((SliceManifold.metric R.flow t n).restrictOpen (V t)) (D s t) =
            scaleMetric ((-(t : ℝ))/(-(s : ℝ)))
              (div_pos (neg_pos.mpr t.2) (neg_pos.mpr s.2))
              ((SliceManifold.metric R.flow s n).restrictOpen (V s))) ∧
          (∀ s t x, Φ s t (native s x) = native t (D (past s) (past t) x)) ∧
          (∀ s t x y, e (past t) y = maximalIntegralCurve Z (e (past s) x) ((t : ℝ) - s) →
            Φ s t (native s x) = native t y) ∧
          (∀ s t x y, dist (Φ s t x) (Φ s t y) =
            ((solitonScale t : ℝ) / solitonScale s) * dist x y) ∧
          (∀ r s t x, Φ s t (Φ r s x) = Φ r t x) ∧
          (∀ s x, Φ s s x = x) ∧ ∀ s t, (Φ s t).symm = Φ t s

set_option maxHeartbeats 1000000 in
-- The entire action implication is transported from the finrank fibers to their dimension-four presentation.
/-- Complete the characteristic on the very four-dimensional time-product metric and fibers
used by the native kernel construction. The dimension equality transports the entire statement
before choosing the metric, embeddings or common laws. -/
theorem original_completed_slice_action_for_the_four_dimensional_characteristic
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (future : Q.flow.IsFutureContinuous)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (polePoint : Q.flow.Slice ⟨0, full.ge (mem_Iic.mpr le_rfl)⟩)
    (σ : ℕ → ℕ) (mono : StrictMono σ)
    (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
      P.originalSelectedSmoothLocus full (dim.symm ▸ conc) (σ ∘ κ) =
        P.originalSelectedSmoothLocus full (dim.symm ▸ conc) σ)
    {ι : Type} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (cover : ∀ z ∈ P.originalSelectedSmoothLocus full (dim.symm ▸ conc) σ,
      ∃ j, ∃ y : (K j).lim.Carrier,
      ∃ ht : (z.time : ℝ) ∈ interior (K j).lim.times,
        (K j).lim.toSpaceTime (y,⟨_,interior_subset ht⟩) = z)
    (image : (⋃ i,range (K i).lim.toSpaceTime) =
      P.originalSelectedSmoothLocus full (dim.symm ▸ conc) σ) :
    P.HasCompletedActionFromNativeCommonLaws full σ K W 4 := by
  let goal := P.HasCompletedActionFromNativeCommonLaws full σ K W
  have atRank : goal (Module.finrank ℝ E) := by
    intro concentration
    exact P.original_completed_slice_action_from_prescribed_native_laws dim full pole conc
      future h17 hthree vanish good W anchor polePoint σ mono stable K cover image
  exact Eq.mp (congrArg goal dim) atRank

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
