/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedActualUnitSolitonOnMetricModels
import RicciFlow.VolumeDichotomy.ClosedActualSmoothUnitPotentialOnMetricModels
import RicciFlow.VolumeDichotomy.ClosedCubicTubesOnPhysicalSolitonSlices
import RicciFlow.VolumeDichotomy.FullBamlerThreeSplitUnitRadius

/-! # One physical distinguished potential for every pointed chart of the soliton action -/
noncomputable section
open Set Filter Function MeasureTheory Topology DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness Bamler Bamler.MetricFlow Bamler.SmoothFlow
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option backward.isDefEq.respectTransparency false in
/-- A single continuous potential on the action space agrees with the native
distinguished density potential at every regular point of the unit slice and
solves the full shrinking soliton tensor equation on every pointed metric chart. -/
theorem original_unit_soliton_potential_in_action_coordinates
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (terminal : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (future : Q.flow.IsFutureContinuous)
    (reg : BamlerCurvatureRadiusStatement E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    {hT : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))} {X : Type u}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel hT (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X) (o : X) :
    let R := P.originalOpenPairs none
    let s : R.times := ⟨-1, show (-1 : ℝ) < 0 by norm_num, full.ge (by norm_num)⟩
    let t : ↥(Q.times ∩ Iio (0 : ℝ)) := ⟨-1,full.ge (by norm_num),by norm_num⟩
    let e := SliceManifold.toSlice (F := R.flow) (n := 4) s.2
    HasCubicCoordinateTubeBound (A.phiInv t o) (range e)ᶜ →
    ∃ V : X → ℝ, Continuous V ∧
      (∀ z, V (A.phi t (e z)) = distinguishedUnitPotential (Q := Q) 4 full (e z)) ∧
      ∀ (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → X),
        IsOpenEmbedding j → (∀ x : M.M, ∃ B ∈ 𝓝 x, ∀ y ∈ B, ∀ z ∈ B,
          edist (j y) (j z) = riemannianEDistOf M.metric y z) →
        ∃ sm : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (V ∘ j), gradientRicciSoliton M.metric ⟨V ∘ j,sm⟩ 1 := by
  intro R s t e tubes
  let u : X → R.flow.Slice s := A.phiInv t
  have iso : Isometry u := by
    apply Isometry.of_dist_eq
    intro x y
    change @dist ((tangentNegativeFlow Q).Slice t) _ (A.phiInv t x) (A.phiInv t y) = dist x y
    have d := A.dist_eq t (A.phiInv t x) (A.phiInv t y)
    simpa only [A.phi_phiInv,show solitonScale t = 1 by norm_num [solitonScale,t],
      NNReal.coe_one,one_mul] using d
  have op : IsOpenEmbedding u := iso.isEmbedding.isOpenEmbedding_of_surjective
    (fun y => ⟨A.phi t y,A.phiInv_phi t y⟩)
  obtain ⟨V,cont,same,_,_,smooth⟩ := P.original_distinguished_unit_potential_smooth_on_metric_models
    dim full terminal conc future reg.toUnitSplitStatic reg.toClosedPastThreeSplitUnitRegularity
    vanish good W anchor (u o) tubes
  refine ⟨V ∘ u,cont.comp iso.continuous,fun z => ?_,?_⟩
  · exact (congrArg V (A.phiInv_phi t (e z))).trans (same z)
  · intro M j hj distances
    have metric (x : M.M) : ∃ B ∈ 𝓝 x, ∀ y ∈ B, ∀ z ∈ B,
        edist (u (j y)) (u (j z)) = riemannianEDistOf M.metric y z := by
      obtain ⟨B,hB,localDistance⟩ := distances x
      exact ⟨B,hB,fun y hy z hz => (iso.edist_eq _ _).trans (localDistance y hy z hz)⟩
    have sm := smooth M (u ∘ j) (op.comp hj) metric
    exact ⟨sm,P.original_unit_distinguished_soliton_on_metric_model dim full terminal conc future
      reg.toUnitSplitStatic reg.toClosedPastThreeSplitUnitRegularity vanish good M (u ∘ j)
      (op.comp hj) metric V same sm⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
