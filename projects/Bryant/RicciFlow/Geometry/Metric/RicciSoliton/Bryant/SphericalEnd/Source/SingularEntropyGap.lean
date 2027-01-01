/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalEntropyThreshold
import RicciFlow.Bamler.MetricFlow.PointConvergencePadding
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDomain

/-! # A uniform recentered entropy loss at every zero-radius point

Every original subsequence converging to the same negative-time point retains
its curvature-radius limit. At a zero-radius point the normalized Nash entropy
stays strictly below one dimensional negative threshold at each fixed scale.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair Bamler.SmoothFlow DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Regularity
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
local notation "Ps" => B.subsequencePairs D.index

/-- The pointwise radius limit is hereditary under arbitrary cofinal subsequences,
even when their marked approximating points are chosen after the subsequence. -/
theorem RadiusAtlas.tendsto_radius_subsequence {κ : ℕ → ℕ} (hκ : StrictMono κ)
    (z : (Ps none).flow.SpaceTime) (hz : (z.time : ℝ) < 0)
    (ys : ∀ i, (Ps (some (κ i))).flow.SpaceTime)
    (hy : (D.correspondence.reindex (Option.map κ)).PointConvergesWithin
      (fun o => (extend (P := fun o => Ps (o.map κ)) z ys o).time)
      (fun o => (extend (P := fun o => Ps (o.map κ)) z ys o).point) ∅) :
    Tendsto (fun i => curvatureRadius (B.originalSolution (D.index (κ i)))
      (ys i).point.val (ys i).time) atTop (𝓝 (D.radius z)) := by
  classical
  let t (i : ℕ) : (Ps (some i)).times := ⟨0, by
    change -((D.index i : ℝ) + 1) < 0 ∧ (0 : ℝ) ≤ 0
    exact ⟨neg_neg_of_pos (by positivity), le_rfl⟩⟩
  let ds : ∀ i, (Ps (some i)).flow.SpaceTime :=
    fun i => ⟨t i, Classical.choice ((Ps (some i)).nonempty_slice (t i))⟩
  obtain ⟨xs, hxs⟩ := D.setting.exists_pointConvergesWithin_extend z ds
  have hb := D.point_iff id
  rw [Option.map_id] at hb
  have hx : D.correspondence.PointConvergesWithin (fun o => (extend (P := Ps) z xs o).time)
      (fun o => (extend (P := Ps) z xs o).point) ∅ := (hb _ _).mp hxs
  have hpad := pointConvergesWithin_padSubseq D.correspondence z xs hκ ys hx hy
  have hrad := (D.supported_point_limits z hz (padSubseq ys xs) hpad).comp hκ.tendsto_atTop
  apply hrad.congr'
  exact Eventually.of_forall fun i => congrArg (fun y : (Ps (some (κ i))).flow.SpaceTime =>
    curvatureRadius (B.originalSolution (D.index (κ i))) y.point.val y.time)
      (padSubseq_apply hκ ys xs i)

/-- One dimension-only threshold detects zero-radius limits, even along further
selected physical poles and times. Each fixed positive radius is allowed. -/
theorem exists_original_zero_radius_entropy_gap (B : PhysicalSourceSlabs R) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ (κ : ℕ → ℕ), StrictMono κ →
      ∀ (t : ∀ i, physicalWindow (κ i)) (x : ℕ → S.Space) (s : ℝ),
        Tendsto (fun i => (t i : ℝ)) atTop (𝓝 s) →
        Tendsto (fun i => curvatureRadius (B.originalSolution (κ i)) (x i) (t i)) atTop (𝓝 0) →
        ∀ r : ℝ, 0 < r → ∀ᶠ i in atTop, pointedNashEntropy (B.originalSolution (κ i)).base.metric
          (B.normalizedKernel (κ i)) ((t i : ℝ) - r ^ 2) (t i) (x i) < -ε := by
  obtain ⟨ε, hε, he1, hreg⟩ := exists_original_nash_curvature_threshold B
  refine ⟨ε, hε, he1, ?_⟩
  intro κ hκ t x s ht hz r hr
  by_contra h
  rw [not_eventually] at h
  obtain ⟨ψ, hψ, hg⟩ := extraction_of_frequently_atTop h
  have hh := hreg (κ ∘ ψ) (hκ.comp hψ) (fun i => t (ψ i)) (x ∘ ψ) s
    (ht.comp hψ.tendsto_atTop) r hr (Eventually.of_forall fun i => le_of_not_gt (hg i))
  have hpos := ENNReal.ofReal_pos.mpr (mul_pos hε hr)
  exact hpos.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds (hz.comp hψ.tendsto_atTop) hh)

end BryantBlueprint.PhysicalSourceSlabs
