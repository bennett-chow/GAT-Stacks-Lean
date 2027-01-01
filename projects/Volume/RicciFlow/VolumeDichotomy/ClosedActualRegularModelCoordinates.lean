/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedActualCoherentMetricPotentialOverlap
import RicciFlow.VolumeDichotomy.ClosedActualCoherentOrbitNativeGerms
import RicciFlow.VolumeDichotomy.ClosedMetricModelKernelData

/-! # Geometric coordinates for actual regular soliton kernel tests -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- Purely geometric data on the regular part of the fixed model. All identities
are on their entire open overlap. This predicate contains neither a kernel
smoothness assumption nor a heat equation; its field is the actual same-metric
characteristic. -/
def HasActualRegularModelCoordinates
    (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (W : ℝ)
    {hI : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel hI (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    (bad : Set X) (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4))
    (j : M.M → X) (f : M.M → ℝ) :
    let S := P.originalOpenPairs none
    let n := Module.finrank ℝ E
    let charts := range fun i => (K i).lim
    let Y := CoveredRegularSpacetime S.flow charts n
    let J := coveredSpacetimeModel n
    let ss := P.original_strict_past_setting full conc
    let ord := ss.ordConnected_times none
    letI : IsManifold J ∞ Y := CoveredRegularSpacetime.isManifold_of_isHConcentrated
      (ss.hConcentrated none)
    let _pot := coveredDistinguishedPotential S ord charts n W
    (G : SmoothRiemannianMetric J Y) → Prop := by
  intro S n charts Y J ss ord pot G
  letI : IsManifold J ∞ Y := CoveredRegularSpacetime.isManifold_of_isHConcentrated
    (ss.hConcentrated none)
  let Z := CoveredSpacetime.characteristic G pot
  exact ∀ (t : ℝ) (band : t ∈ Ioo (-2 : ℝ) (-1)), ∀ x : M.M, j x ∉ bad →
    ∃ (e : M.M → Y) (B : Opens M.M), x ∈ B ∧ ContMDiffAt (𝓡 4) J ∞ e x ∧
      CoveredSpacetime.clock (e x) = -1 ∧
      t-(-1) ∈ maximalIntegralCurveInterval Z (e x) ∧
      (∀ (r : ↥(Q.times ∩ Iio (0 : ℝ))) (y : M.M), y ∈ B →
        (CoveredRegularSpacetime.nativePoint (maximalIntegralCurve Z (e y) ((r : ℝ)-(-1)))).val =
          ⟨⟨r,r.2.2,r.2.1⟩,A.phiInv r (j y)⟩) ∧
      ∃ (φ : S.flow.RegularChart) (_ : φ.dim = 4) (ht : t ∈ interior φ.times)
        (U : Opens M.M) (_ : x ∈ U) (k : U → φ.Carrier)
        (hk : IsLocalDiffeomorph (𝓡 4) (𝓡 φ.dim) ∞ k),
        localPullMetric (φ.metric t) k hk =
          scaleMetric (-t) (neg_pos.mpr (band.2.trans (by norm_num)))
            (M.metric.restrictOpen U) ∧
        (∀ y : U, φ.toSpaceTime (k y,⟨t,interior_subset ht⟩) =
          ⟨⟨t,band.2.trans (by norm_num),full.ge (le_of_lt (band.2.trans (by norm_num)))⟩,
            A.phiInv
              ⟨t,full.ge (le_of_lt (band.2.trans (by norm_num))),band.2.trans (by norm_num)⟩
              (j y.val)⟩) ∧
        (fun y : U => -Real.log (pullFun φ id (nonterminalDensity ord S.conjugate) (t,k y)) -
          (4 : ℝ)/2 * Real.log (4*Real.pi*(0-t)) - W) = fun y => f y.val - W

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
