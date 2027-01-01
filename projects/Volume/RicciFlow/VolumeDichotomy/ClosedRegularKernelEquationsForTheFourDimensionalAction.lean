/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedActualModelCoordinatesFromCoherentAction
import RicciFlow.VolumeDichotomy.ClosedActualRegularSolitonKernelEquations

/-! # Both original kernel tests on the four-dimensional time-product metric -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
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

/-- The two original equations on the prescribed action, with the dimension of its spacetime
charts explicit. The physical slice maps, distances, and potential trace have dimension four. -/
def RegularKernelConsumerOnCoherentSpacetime
    (full : Q.times = Iic 0) (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) {ι : Type*} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (W : ℝ)
    {hI : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel hI (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    (bad : Set X) (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → X)
    (f : C^∞⟮𝓡 4, M.M; ℝ⟯) (n : ℕ) : Prop :=
    let T := Q.times ∩ Iio (0 : ℝ)
    let S := P.originalOpenPairs none
    let charts := range fun i => (K i).lim
    let Y := CoveredRegularSpacetime S.flow charts n
    let J := coveredSpacetimeModel n
    let ss := P.original_strict_past_setting full conc
    let ord := ss.ordConnected_times none
    letI : IsManifold J ∞ Y := CoveredRegularSpacetime.isManifold_of_isHConcentrated
      (ss.hConcentrated none)
    let pot := coveredDistinguishedPotential S ord charts n W
    let V (r : T) := P.originalAtlasSliceDomain σ K r 4
    let b : T := ⟨-1,full.ge (by norm_num),by norm_num⟩
    let i (r : T) (y : V r) := SliceManifold.toSlice (F := S.flow)
      (show (r : ℝ) ∈ S.times from ⟨r.2.2,r.2.1⟩) y.val
    ∀ (G : SmoothRiemannianMetric J Y), CoveredSpacetime.HasTimeProductMetric G →
      let Z := CoveredSpacetime.characteristic G pot
      ∀ (e : (r : T) → V r → Y)
        (_ : ∀ r y, CoveredRegularSpacetime.nativePoint (e r y) = (y.val : S.flow.regularPart))
        (D : (r : T) → V b ≃ₘ⟮𝓡 4,𝓡 4⟯ V r)
        (_ : ∀ r y, e r (D r y) = maximalIntegralCurve Z (e b y) ((r : ℝ)-b))
        (_ : ∀ r y, A.phiInv r (A.phi b (i b y)) = i r (D r y))
        (_ : ∀ (r : T), Diffeomorph.pullbackMetricCross
          ((SliceManifold.metric S.flow r 4).restrictOpen (V r)) (D r) =
          scaleMetric (-(r : ℝ)) (neg_pos.mpr r.2.2)
            ((SliceManifold.metric S.flow b 4).restrictOpen (V b)))
        (_ : V b = ⊤)
        [Nonempty (SliceManifold S.flow b 4)] [SigmaCompactSpace (SliceManifold S.flow b 4)]
        (_ : ∀ x : M.M, j x ∉ bad → ∃ y : V b, A.phi b (i b y) = j x)
        (_ : ∀ (x : M.M) (y : V b), A.phi b (i b y) = j x →
          distinguishedUnitPotential (Q := Q) 4 full (i b y) = f x),
        HasRegularSolitonKernelEquations A bad M j f

set_option maxHeartbeats 1200000 in
-- Both evolution equations use the same covered spacetime after transporting the model dimension.
/-- The native coordinate proof and both evolution equations operate on the same characteristic
as the trajectory witness after specializing the whole implication to dimension four. -/
theorem original_regular_kernel_equations_for_the_four_dimensional_action
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (terminal : Q.HasSingletonSlice 0) (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (reg : BamlerCurvatureRadiusStatement E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (σ : ℕ → ℕ) (mono : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (W : ℝ)
    {hI : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel hI (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    (bad : Set X) (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → X)
    (hj : Topology.IsOpenEmbedding j)
    (distances : ∀ p : M.M, ∃ B ∈ 𝓝 p, ∀ x ∈ B, ∀ y ∈ B,
      edist (j x) (j y) = riemannianEDistOf M.metric x y) (f : C^∞⟮𝓡 4, M.M; ℝ⟯) :
    P.RegularKernelConsumerOnCoherentSpacetime full (dim.symm ▸ conc) σ K W A bad M j f 4 := by
  let goal := P.RegularKernelConsumerOnCoherentSpacetime full (dim.symm ▸ conc) σ K W A bad M j f
  have atRank : goal (Module.finrank ℝ E) := by
    let S := P.originalOpenPairs none
    let charts := range fun i => (K i).lim
    let Y := CoveredRegularSpacetime S.flow charts (Module.finrank ℝ E)
    let J := coveredSpacetimeModel (Module.finrank ℝ E)
    let ss := P.original_strict_past_setting full (dim.symm ▸ conc)
    intro G prod _Z e point D endpoint orbit scale whole _non _sigma representatives trace
    let : IsManifold J ∞ Y := CoveredRegularSpacetime.isManifold_of_isHConcentrated
      (ss.hConcentrated none)
    apply P.actual_regular_soliton_kernel_equations_of_native_coordinates dim full terminal conc
      reg vanish good σ K W A bad M j f G prod
    exact P.actual_model_coordinates_from_coherent_regular_action dim full (dim.symm ▸ conc)
      vanish good σ mono K W A bad M j hj distances f G prod e point D endpoint orbit scale
      whole representatives trace
  exact Eq.mp (congrArg goal dim) atRank

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
