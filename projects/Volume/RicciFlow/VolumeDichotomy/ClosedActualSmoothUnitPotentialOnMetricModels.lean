/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedUnitIntrinsicTraceOnTheMetricModel
import RicciFlow.VolumeDichotomy.ClosedCompleteUnitSlicePotential
import RicciFlow.VolumeDichotomy.ClosedSmoothTracePotentialInTheChosenMetricModel

/-! # The distinguished potential at every metric-regular point of the unit slice -/
noncomputable section
open Set Filter Function Metric MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.MetricFlow Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option backward.isDefEq.respectTransparency false in
/-- The same distinguished potential on the completed unit slice is smooth on every
four-dimensional metric model, including at points originally omitted by the regular
slice. The geometric tube estimate concerns only the actual omitted positions. -/
theorem original_distinguished_unit_potential_smooth_on_metric_models
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (future : Q.flow.IsFutureContinuous)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W)) :
    let R := P.originalOpenPairs none
    let s : R.times := ⟨-1,show (-1 : ℝ) < 0 by norm_num,full.ge (by norm_num)⟩
    let X := R.flow.Slice s
    let e := SliceManifold.toSlice (F := R.flow) (n := 4) s.2
    ∀ (o : X),
      (∀ (k : ℕ) (U : Set X) (f : X → EuclideanSpace ℝ (Fin 4)) (L : ℝ≥0),
        LipschitzOnWith L f U → ∃ C > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r, 0 < r → r < δ →
          volume (thickening r (f '' ((closedBall o (k : ℝ) ∩ (range e)ᶜ) ∩ U))) < ⊤ ∧
          volume.real (thickening r (f '' ((closedBall o (k : ℝ) ∩ (range e)ᶜ) ∩ U)))
            ≤ C * r ^ 3) →
      ∃ F : X → ℝ, Continuous F ∧
        (∀ z, F (e z) = distinguishedUnitPotential (Q := Q) 4 full (e z)) ∧
        (∀ y, W ≤ F y) ∧ LipschitzWith 1 (fun y => Real.sqrt (1 + (F y - W))) ∧
        ∀ (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4)) (j : M.M → X),
          Topology.IsOpenEmbedding j →
          (∀ x : M.M, ∃ B ∈ 𝓝 x, ∀ y ∈ B, ∀ z ∈ B,
            edist (j y) (j z) = riemannianEDistOf M.metric y z) →
          ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (F ∘ j) := by
  intro R s X e o tubes
  obtain ⟨F,cont,same,floor,lip,_⟩ :=
    P.original_unit_distinguished_potential_continuous_extension dim full pole conc future
      h17 hthree vanish good W anchor
  refine ⟨F,cont,same,floor,lip,?_⟩
  intro M j hj distances p
  have emb := SliceManifold.isOpenEmbedding_toSlice_of_ne_zero (F := R.flow) s.2
    (by decide : 4 ≠ 0)
  apply metric_model_smooth_potential_of_trace_on_regular_locus o (range e)ᶜ
    emb.isOpen_range.isClosed_compl tubes M j hj p (distances p) (F ∘ j)
    (cont.comp hj.continuous) 1
  intro y hy
  have regular : j y ∈ range e := Classical.byContradiction hy
  have data := P.original_unit_distinguished_trace_on_metric_model dim full pole conc h17 hthree
    vanish good M j hj distances F same y regular
  refine ⟨data.1,?_⟩
  rw [mul_one,show (4 : ℝ) / 2 = 2 by norm_num]
  exact data.2

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
