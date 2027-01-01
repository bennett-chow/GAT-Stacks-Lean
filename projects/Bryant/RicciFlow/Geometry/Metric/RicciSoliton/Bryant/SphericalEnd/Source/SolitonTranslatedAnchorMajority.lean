/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AnchoredBlowdownSlice
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.HeatCenterAnchoredStage
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CanonicalPhysicalCorrespondence

/-! # The genuine H-center majority on the marked original slice -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open Bamler.MetricFlow Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal ENNReal
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    {g : SmoothRiemannianMetric I₄ M} {S : ClosedFlowSource.{u}}
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))}
    (hdom : Iio (0 : ℝ) ⊆ P.times)

attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact

open Bamler.MetricFlowPair DifferentialGeometry.CheegerGromovCompactness
open Metric DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩

open RicciFlow.Analysis.Heat.Evolving.Pseudolocality

namespace AnchoredBlowdownStage
variable {hdom} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
  [∀ n, NeZero (l n)] {x₀ : ℕ → M} {b : P.times} {q : P.flow.Slice b}
  {d : ℕ → ℝ≥0} [∀ n, NeZero (d n)] {hd : ∀ n, 0 < (d n : ℝ)} {u : ℝ}
  {T ε : ℕ → ℝ} {order : ℕ → ℕ}
  (A : ∀ n, AnchoredBlowdownStage (g := g) hdom t p l (x₀ n) b q
    (d n) (hd n) u (T n) (ε n) (order n))
  {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (htan : P.IsTangentFlowAlong b q Q d) (hT : Tendsto T atTop atTop)
  (hε : Tendsto ε atTop (𝓝 0)) (hzero : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 0))
local notation "R" => physicalSequence A htan hT hε hzero

/-- On every sufficiently late canonical source slab, its *actual* distinguished
measure has at least half its mass in the prescribed fixed-radius ball about
the original mark, at the moving time chosen by the first comparison. -/
theorem eventually_original_anchor_majority (B : PhysicalSourceSlabs (R)) (hu : u < 0)
    {r : ℝ} (hm : ∀ᶠ i in atTop, (A i).HasMajority hdom r) :
    ∀ᶠ j in atTop, ∃ hs : sliceTime A (B.index j) ∈ physicalWindow j,
      1 / 2 ≤ ((B.measures j).probability ⟨sliceTime A (B.index j),hs⟩).toMeasure.real
        (riemannianClosedBallOf (M := S.Space) ((R).physicalMetricFamily (B.index j)
          (sliceTime A (B.index j))) (A (B.index j)).mark r) := by
  let c (j : ℕ) := sliceTime A (B.index j)
  have hcl : Tendsto c atTop (𝓝 u) := (tendsto_sliceTime A hε).comp B.strictMono.tendsto_atTop
  filter_upwards [B.strictMono.tendsto_atTop.eventually hm,
    PhysicalSourceSlabs.eventually_subset_physicalWindow (u-1) 0 (fun _ h => h.2),
    hcl.eventually_const_lt (sub_one_lt u),hcl.eventually_lt_const hu] with j hj hwin hlow hup
  let i := B.index j
  have hs : c j ∈ physicalWindow j := hwin ⟨hlow.le,hup.le⟩
  let v := retainedTime A htan hT hε hzero hu i
  have hrow := B.map_sliceIsometry_probability j v hs
  have he : ((B.measures j).probability ⟨sliceTime A i,hs⟩).toMeasure =
      (((A i).slab.measure (A i).slab.rescaled (A i).stage).probability (A i).slice).toMeasure :=
    hrow.symm.trans (retainedTime_probability A htan hT hε hzero hu i)
  refine ⟨hs,?_⟩
  have hg : (R).physicalMetricFamily i (sliceTime A i) = _ :=
    retainedTime_metric A htan hT hε hzero hu i
  rw [he,hg]
  change 1 / 2 ≤ ENNReal.toReal _
  rw [show (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞).toReal by norm_num]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact le_of_lt hj

end AnchoredBlowdownStage
end BryantBlueprint.SmoothCylindricalModel
