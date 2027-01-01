/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedFourDimensionalActionFromTheSameNativeLaws
import RicciFlow.VolumeDichotomy.ClosedNormalizedSolitonOrbitsOnDenseFibers
import RicciFlow.VolumeDichotomy.ClosedAllPairsNativeLawBeforePointwiseContinuation

/-! # Normalize the same complete characteristic action using the native kernel comparison -/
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

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

set_option maxHeartbeats 1200000 in
-- The reference-slice normalization uses the same completed maps in the two-point kernel identity.
/-- Apply the actual native kernel normalization to the distance homotheties from the common
probability laws. The regular diffeomorphisms inside the normalized action follow the maximal
characteristics of precisely the supplied time-product metric. -/
theorem original_normalized_action_on_the_prescribed_characteristics
    (full : Q.times = Iic 0) (σ : ℕ → ℕ) {ι : Type}
    (K : ι → ConvergenceChart (fun m => P.originalOpenPairs (m.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (W : ℝ)
    (action : P.HasCompletedActionFromNativeCommonLaws full σ K W 4)
    (concentration : Q.flow.IsHConcentrated (bamlerHn 4)) :
    let R := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
    let ord : R.times.OrdConnected :=
      (show R.times = Iio (0 : ℝ) from
        inter_eq_left.mpr (Iio_subset_Iic_self.trans full.ge)).symm ▸ ordConnected_Iio
    let n : ℕ := 4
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
        ∀ (μ : (a : R.times) → Measure X),
        (∀ s, IsProbabilityMeasure (μ s)) →
        (∀ s, ((R.conjugate.probability s : Measure _).comap
          (fun x : Vr s => SliceManifold.toSlice (F := R.flow) s.2 x.val)).map (er s) = μ s) →
        (∀ s a : R.times, (μ s).map (fun x => maximalIntegralCurve Z x ((a : ℝ)-s)) = μ a) →
        (∀ s : R.times, ∀ᵐ x ∂μ s, ∀ a : R.times,
          (a : ℝ)-s ∈ maximalIntegralCurveInterval Z x) →
        let T := Q.times ∩ Iio (0 : ℝ)
        let past (s : T) : Iio (0 : ℝ) := ⟨s,s.2.2⟩
        let S := tangentNegativeFlow Q
        let base : T := ⟨-1,full.ge (by norm_num),by norm_num⟩
        let i (s : T) (v : V (past s)) : S.Slice s :=
          SliceManifold.toSlice (F := R.flow) (show (s : ℝ) ∈ R.times from ⟨s.2.2,s.2.1⟩) v.val
        (∀ (Φ : (s t : T) → S.Slice s ≃ S.Slice t),
          (∀ s t x y, dist (Φ s t x) (Φ s t y) =
            ((solitonScale t : ℝ) / solitonScale s) * dist x y) →
          (∀ r s t x, Φ s t (Φ r s x) = Φ r t x) →
          (∀ (s t : T) (v : V (past s)) (w : V (past t)),
            (t : ℝ)-s ∈ maximalIntegralCurveInterval Z (e (past s) v) →
            e (past t) w = maximalIntegralCurve Z (e (past s) v) ((t : ℝ)-s) →
            Φ s t (i s v) = i t w) →
          ∃ (hT : IsSolitonTimes T)
            (A : SolitonModel hT S (tangentNegativeConjugate Q) (NormalizedSlice hT S base)),
            ∀ t x, A.phi t x = NormalizedSlice.mk hT S base (Φ t base x)) →
        ∃ (hT : IsSolitonTimes T)
          (A : SolitonModel hT S (tangentNegativeConjugate Q) (NormalizedSlice hT S base))
          (D : (s t : Iio (0 : ℝ)) → V s ≃ₘ⟮𝓡 n,𝓡 n⟯ V t),
          (∀ s t y, e t (D s t y) = maximalIntegralCurve Z (e s y) ((t : ℝ)-s)) ∧
          (∀ r s t x, D s t (D r s x) = D r t x) ∧
          (∀ s t : Iio (0 : ℝ), Diffeomorph.pullbackMetricCross
            ((SliceManifold.metric R.flow t n).restrictOpen (V t)) (D s t) =
            scaleMetric ((-(t : ℝ))/(-(s : ℝ)))
              (div_pos (neg_pos.mpr t.2) (neg_pos.mpr s.2))
              ((SliceManifold.metric R.flow s n).restrictOpen (V s))) ∧
          ∀ s t y, A.phiInv t (A.phi s (i s y)) = i t (D (past s) (past t) y) := by
  intro R ord n A X J c F V kernels mass G prod Z e closed point fiber Vr er μ prob mapped
    move live T past S base i realize
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated c
  obtain ⟨smooth,unit,_⟩ := covered_time_product_characteristic_native_data
    R ord inter_subset_left A n c W G prod
  have common := P.original_prescribed_native_common_laws_before_continuation
    full σ K c n er μ (fun s => closed ⟨s,s.2.1⟩) (fun s => point ⟨s,s.2.1⟩)
    prob mapped Z smooth unit move live
  obtain ⟨D,Φ,endpoint,fiberComp,pull,hit,agree,distances,comp,_,_⟩ :=
    action concentration kernels mass G prod e closed point fiber common
  obtain ⟨hT,model,coords⟩ := realize Φ distances comp (fun s t v w _ h => agree s t v w h)
  exact ⟨hT,model,D,endpoint,fiberComp,pull,fun s t y =>
    (normalized_soliton_transfer_eq_coherent_slice_map model Φ comp coords s t (i s y)).trans
      (hit s t y)⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
