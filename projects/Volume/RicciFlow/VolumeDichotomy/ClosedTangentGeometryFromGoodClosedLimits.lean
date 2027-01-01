/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSelectedTangentGeometryFromTrajectories
import RicciFlow.VolumeDichotomy.ClosedSelectedTangentNativeEntropy
import RicciFlow.VolumeDichotomy.FutureContinuousPublishedInputs

/-! # Selection of a tangent for the original Appendix B geometry hypothesis -/
noncomputable section
open Set Filter Metric MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow Bamler.SmoothFlow
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- The common action on the actual slices, with its kernel first moment tested on dense
trajectories. In Bamler III these are the soliton action and Claim `Cl_HK_no_drift`.
The potential and every transition kernel are those of the specified pair. -/
structure ClosedLimitSolitonTrajectories (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) where
  times : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))
  space : Type u
  [metric : MetricSpace space]
  [measurable : MeasurableSpace space]
  [borel : BorelSpace space]
  action : SolitonModel times (tangentNegativeFlow Q) (tangentNegativeConjugate Q) space
  center : space
  trajectorySet : Set space
  dense : Dense trajectorySet
  drift : ∀ k : ℕ, ∃ D : ℝ≥0, ∀ (s t : ↥(Q.times ∩ Iio (0 : ℝ))) (hst : s ≤ t),
    (s : ℝ) ∈ Icc (-3) (-1) → (t : ℝ) ∈ Icc (-2) (-1) → ∀ x ∈ ball center k ∩ trajectorySet,
      (∫⁻ z, edist (action.phiInv s x) z ∂Q.flow.kernel
        ⟨s,s.2.1⟩ ⟨t,t.2.1⟩ hst (action.phiInv t x)) ≤
        (D * NNReal.sqrt (Real.toNNReal ((t : ℝ) - s)) : ℝ≥0∞)

attribute [local instance] ClosedLimitSolitonTrajectories.metric
  ClosedLimitSolitonTrajectories.measurable ClosedLimitSolitonTrajectories.borel

/-- The remaining part of Bamler III's structure theorem on one future-continuous closed
limit of increasingly selfsimilar rows. The dense-trajectory bounds and the regular-locus
identification must hold for one choice of action on the prescribed pair. -/
def ClosedSelfsimilarTrajectoryRegularityStatement
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (N : Type u) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N] [ConnectedSpace N] : Prop :=
  ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
    ∀ {L : ℝ} {T : MetricFlowPair.{u} (Iic (0 : ℝ))},
      ∀ P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L T,
      T.times = Iic 0 → T.HasSingletonSlice 0 → T.flow.IsFutureContinuous →
      T.flow.IsHConcentrated (bamlerHn 4) → (∀ t, CompleteSpace (P.comparison.Space t)) →
      (∀ t, SeparableSpace (P.comparison.Space t)) → ∀ (ε : ℕ → ℝ) (W : ℝ),
      Tendsto ε atTop (𝓝 0) → (∀ n, P.rowAlmostSelfsimilar n 0 (P.pole n) (ε n) 1) →
      Tendsto P.unitNashAnchor atTop (𝓝 W) →
      ∃ A : ClosedLimitSolitonTrajectories T, ∀ (s : T.times) (hs : (s : ℝ) < 0),
        ∀ x : A.space, IsMetricRegularPoint 4 x →
          T.flow.IsRegularPoint ⟨s,A.action.phiInv ⟨s,s.2,hs⟩ x⟩

/-- At the frozen Appendix B consumer, the remaining tangent inputs concern only closed
limits of increasingly selfsimilar rows with convergent physical Nash anchors. Selection
of the rows and scales, the original entropy, shrinking slices, spatial covers, and
Gaussian detection are all supplied by the proof. -/
theorem futureContinuousClosedTangentGeometry_of_selfsimilar_trajectories
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (trajectories : ClosedSelfsimilarTrajectoryRegularityStatement E N) :
    FutureContinuousClosedTangentGeometryStatement E N := by
  intro dim h hh L Q _ conc pole ⟨P⟩ full b hb z
  obtain ⟨s,hs,admit,selection⟩ := P.exists_presented_tangent_with_native_entropy dim
    h17 hthree (dim.symm ▸ conc) full pole hb z
  dsimp only at selection
  obtain ⟨xs,hxs,conv,budget,hbudget,applyTest⟩ := selection
  let ε (k : ℕ) : ℝ := (1 / 2) * (1 / ((k : ℝ) + 1))
  have pos (k : ℕ) : ε k ∈ Ioo (0 : ℝ) 1 := by
    have up : 1 / ((k : ℝ) + 1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨by dsimp [ε]; positivity, by dsimp [ε]; linarith⟩
  have vanish : Tendsto ε atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/2 : ℝ)
  obtain ⟨X,κ,idx,_,zero,_,_,good,anchors,_,_⟩ := applyTest ε pos vanish
  have tc : X.tangent.flow.IsHConcentrated (bamlerHn 4) := by
    simpa only [dim] using (X.bounds _ Subset.rfl).concentrated
  obtain ⟨A,reg⟩ := trajectories dim X.presentation X.all_times X.pole X.future_continuous tc
    X.closedComparison_complete X.closedComparison_separable (ε ∘ κ) _ zero good anchors
  refine ⟨P.geometry_of_selected_tangent_and_trajectory_drift pole conc
    X.toClosedInteriorPresentedTangent dim h17 hthree zero (.of_forall good) anchors A.action
    A.center A.trajectorySet A.dense A.drift ?_⟩
  intro t ht y hy
  let a : ↥(X.tangent.times ∩ Iio (0 : ℝ)) := ⟨t,t.2,ht⟩
  let : NeZero (solitonScale a) := ⟨(solitonScale_pos ht).ne'⟩
  let e := (A.action.slice a).toDilationEquiv |>.trans
    (ScaledMetric.dilationEquiv (solitonScale a) A.space).symm
  have model : IsMetricRegularPoint 4 (A.action.phi a y) :=
    (metricRegularPoint_dilation_iff 4 e y).mpr hy
  have actual := reg t ht (A.action.phi a y) model
  exact (congrArg (fun v : X.tangent.flow.Slice t => X.tangent.flow.IsRegularPoint ⟨t,v⟩)
    (A.action.phiInv_phi a y)).mp actual

end RicciFlow.VolumeDichotomy
