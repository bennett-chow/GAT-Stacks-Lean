/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AnchoredBlowdownSequence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CanonicalPhysicalFlows

/-! # Actual times, metrics and conjugate rows of the spatial comparison -/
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
  (hε : Tendsto ε atTop (𝓝 0))
  (hzero : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 0))

local notation "R" => physicalSequence A htan hT hε hzero

/-- The selected physical slice in the second blowdown units. -/
abbrev sliceTime (n : ℕ) : ℝ := (d n : ℝ)^2 * (((A n).slice : ℝ) - (b : ℝ))

omit [∀ n, NeZero (d n)] in
include hε in
theorem tendsto_sliceTime : Tendsto (sliceTime A) atTop (𝓝 u) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun n => u-ε n) atTop (𝓝 u) by simpa using hε.const_sub u)
    tendsto_const_nhds (fun n => (A n).slice_time.1.le) (fun n => (A n).slice_time.2.le)

omit [∀ n, NeZero (d n)] in
private theorem preTime_eq (n : ℕ) :
    (b : ℝ) + sliceTime A n / (d n : ℝ)^2 = (A n).slice := by
  dsimp only [sliceTime]
  field_simp [(hd n).ne']
  ring

/-- These moving times are present in the actual, strictly past approximants. -/
def retainedTime (hu : u < 0) (n : ℕ) : ((R).approximant n).times := by
  refine ⟨sliceTime A n,?_⟩
  change sliceTime A n ∈ parabolicTimes _ (d n) (-((d n : ℝ)^2*(b : ℝ)))
  rw [mem_shiftTimes,preTime_eq]
  refine ⟨(A n).slab.slabInclusion _ (A n).slice.2,?_⟩
  have h := ((A n).slice_time.2.trans hu)
  exact sub_neg.mp (neg_of_mul_neg_right h (sq_nonneg _))

theorem retainedTime_metric (hu : u < 0) (n : ℕ) :
    (R).physicalMetricFamily n (retainedTime A htan hT hε hzero hu n) =
      scaleMetric ((d n : ℝ)^2) (sq_pos_of_pos (hd n)) ((A n).slab.metric (A n).stage
        (A n).slice) := by
  let s := (A n).slice
  let i := (A n).index
  have ht' : ((R).physicalPoleTime n : ℝ) + sliceTime A n / (R).metricDilation n =
      (t i : ℝ) + (s : ℝ)/(l i : ℝ)^2 := by
    rw [(R).coe_physicalPoleTime]
    change (t i : ℝ) + (b : ℝ)/(l i : ℝ)^2 +
      (d n : ℝ)^2*((s : ℝ)-(b : ℝ))/((d n : ℝ)*(l i : ℝ))^2 = _
    have hl : (l i : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne _)
    field_simp [(hd n).ne',hl]
    ring
  ext x v w
  change (scaleMetric _ _ (S.solution.family.metric
    (((R).physicalPoleTime n : ℝ) + sliceTime A n / (R).metricDilation n))).inner x v w = _
  simp only [ht',FirstBlowupSlab.metric,rescaledMetricFamily,scaleMetric_inner]
  rw [show (R).metricDilation n = ((d n : ℝ)*(l i : ℝ))^2 by rfl,mul_pow,mul_assoc]

private theorem map_coordinate_probability (n : ℕ) (v : ((R).approximant n).times)
    (h : ((A n).firstPair.flow.pointedPhysicalTime ⟨b, (A n).actual⟩ ((A n).slab.pole
      (A n).stage) (d n) v : ℝ) ∈ Ioc (A n).lower (b : ℝ)) :
    (((R).approximant n).conjugate.probability v).toMeasure.map ((R).physicalCoordinate n v) =
      (((A n).slab.measure (A n).slab.rescaled (A n).stage).probability ⟨_,h⟩).toMeasure := by
  let B := (A n).slab
  let i := (A n).stage
  let E := B.flowIsometry B.fundamental B.rescaled i
  let y := B.pole i
  let τ : Ioc (A n).lower (b : ℝ) := ⟨_,h⟩
  let j : ((R).approximant n).flow.Slice v →
      ((A n).firstPair.flow.restrict (B.slabInclusion i)).Slice τ :=
    (A n).firstPair.flow.pointedPhysicalPoint ⟨b, (A n).actual⟩ y (d n) v
  change (((R).approximant n).conjugate.probability v).toMeasure.map (E.slice τ ∘ j) = _
  have hm : Measurable (j : ((R).approximant n).flow.Slice v →
      ((A n).firstPair.flow.restrict (B.slabInclusion i)).Slice τ) :=
    (A n).firstPair.flow.measurable_pointedPhysicalPoint _ _ _ _
  rw [← Measure.map_map (E.slice τ).continuous.measurable hm]
  apply (congrArg (Measure.map (E.slice τ))
    ((A n).firstPair.flow.map_pointedPhysicalPoint_probability _ y (d n) v)).trans
  exact (E.map_kernel τ ⟨b,B.greatest.1⟩ h.2 y).trans
    ((B.flow B.rescaled i).conjugateHeatKernelOfGreatest_probability B.greatest
      (B.physicalPole i) τ).symm

/-- The actual second distinguished probability in original manifold coordinates
at the selected time is the very row used to select the comparison domain. -/
theorem retainedTime_probability (hu : u < 0) (n : ℕ) :
    let v := retainedTime A htan hT hε hzero hu n
    (((R).approximant n).conjugate.probability v).toMeasure.map ((R).physicalCoordinate n v) =
      (((A n).slab.measure (A n).slab.rescaled (A n).stage).probability (A n).slice).toMeasure := by
  intro v
  let r := (A n).firstPair.flow.pointedPhysicalTime ⟨b, (A n).actual⟩ ((A n).slab.pole
    (A n).stage) (d n) v
  have hr : (r : ℝ) = ((A n).slice : ℝ) := by
    change (sliceTime A n - -((d n : ℝ)^2*(b : ℝ))) / (d n : ℝ)^2 = _
    dsimp only [sliceTime]
    field_simp [(hd n).ne']
    ring
  have hτ : (r : ℝ) ∈ Ioc (A n).lower (b : ℝ) := hr ▸ (A n).slice.2
  exact (map_coordinate_probability A htan hT hε hzero n v hτ).trans
    (congrArg (fun z : Ioc (A n).lower (b : ℝ) => (show Measure S.Space from
      (((A n).slab.measure (A n).slab.rescaled (A n).stage).probability z).toMeasure))
      (Subtype.ext hr))

/-- The genuine probability on a native outer source slab assigns the prescribed
mass to the physical anchor ball. Both recenterings use the identical second pole. -/
theorem retainedTime_slab_concentration (B : PhysicalSourceSlabs (R)) (hu : u < 0) (j : ℕ)
    (hs : sliceTime A (B.index j) ∈ physicalWindow j) :
    let i := B.index j
    ENNReal.ofReal (1-ε i/2) < ((B.measures j).probability ⟨sliceTime A i,hs⟩).toMeasure
      (riemannianClosedBallOf (M := S.Space) ((R).physicalMetricFamily i (sliceTime A i))
        (A i).mark (A i).radius) := by
  intro i
  let v : ((R).approximant (B.index j)).times := retainedTime A htan hT hε hzero hu (B.index j)
  have hv : (v : ℝ) ∈ physicalWindow j := hs
  have hrow := B.map_sliceIsometry_probability j v hv
  have he : ((B.measures j).probability ⟨sliceTime A i,hs⟩).toMeasure =
      (((A i).slab.measure (A i).slab.rescaled (A i).stage).probability (A i).slice).toMeasure :=
    hrow.symm.trans (retainedTime_probability A htan hT hε hzero hu i)
  rw [he]
  have hg : (R).physicalMetricFamily i (sliceTime A i) = _ :=
    retainedTime_metric A htan hT hε hzero hu i
  rw [hg]
  exact (A i).concentration

end AnchoredBlowdownStage
end BryantBlueprint.SmoothCylindricalModel
