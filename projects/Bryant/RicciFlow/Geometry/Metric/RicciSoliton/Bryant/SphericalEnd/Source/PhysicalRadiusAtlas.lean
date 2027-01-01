/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalSubsequencePairs
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RadiusSublevelNullity
import RicciFlow.Bamler.MetricFlow.ConvergenceChart

/-! # Original-source radius, covering estimates, and heat-convergent regular charts

All three conclusions use one sequence of physical Ricci flows, with the
original second poles, and one curvature radius. The chart correspondence
retains the terminal time and describes the same convergent points.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair Bamler.SmoothFlow DifferentialGeometry.PDE.RicciFlow
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs R)

/-- Countable physical Ricci-flow charts cover exactly the positive-radius
strict-past locus. Curvature radii of the full physical flows converge along
every original-point approximation, including ones through the bad set. -/
structure RadiusAtlas (p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩) where
  index : ℕ → ℕ
  strictMono : StrictMono index
  correspondence : Correspondence.{u, u} (fun o => (B.subsequencePairs index o).flow) (Iic 0)
  converges : ConvergesWithinOnCompacts (B.subsequencePairs index) correspondence ∅
  ordConnected : ∀ o, (B.subsequencePairs index o).times.OrdConnected
  nontrivial : ∀ o, (B.subsequencePairs index o).times.Nontrivial
  compatible : RegularPartsCompatible (B.subsequencePairs index)
  radius : (ofConjugateHeatFlowSupport μ).flow.SpaceTime → ℝ≥0∞
  continuous : ContinuousOn radius {z | (z.time : ℝ) < 0}
  zero_iff : ∀ z, (z.time : ℝ) < 0 → (radius z = 0 ↔
    z ∉ smoothSet correspondence ∅ ordConnected nontrivial compatible)
  supported_point_limits :
    ∀ z : (ofConjugateHeatFlowSupport μ).flow.SpaceTime, (z.time : ℝ) < 0 →
      ∀ xs : ∀ k, (B.subsequencePairs index (some k)).flow.SpaceTime,
        correspondence.PointConvergesWithin (fun o => (extend z xs o).time)
          (fun o => (extend z xs o).point) ∅ →
          Tendsto (fun k => curvatureRadius (B.originalSolution (index k))
            (xs k).point.val (xs k).time) atTop (𝓝 (radius z))
  original_point_limits :
    let Cρ := reindexOriginalSources (ofConjugateHeatFlowSupport μ) B.flow B.measures index
      B.originalCorrespondenceOnSupports
    ∀ z : (ofConjugateHeatFlowSupport μ).flow.SpaceTime, (z.time : ℝ) < 0 →
      ∀ (t : ∀ i, physicalWindow (index i)) (x : ℕ → S.Space),
        Cρ.PointConvergesWithin (fun o => match o with | none => z.time | some k => t k)
          (fun o => match o with | none => z.point | some k => x k) ∅ →
        Tendsto (fun i => curvatureRadius (B.originalSolution (index i)) (x i) (t i))
          atTop (𝓝 (radius z))
  covers : HasTerminalSublevelCovers p radius
  terminalCorrespondence :
    Correspondence.{u, u} (fun o => (B.subsequencePairs index o).flow) (Iic 0)
  setting : Setting (B.subsequencePairs index) terminalCorrespondence {0} (bamlerHn 4)
  point_iff : ∀ (θ : ℕ → ℕ) (t : ∀ o, (B.subsequencePairs index (Option.map θ o)).times)
      (x : ∀ o, (B.subsequencePairs index (Option.map θ o)).flow.Slice (t o)),
    (terminalCorrespondence.reindex (Option.map θ)).PointConvergesWithin t x {0} ↔
      (correspondence.reindex (Option.map θ)).PointConvergesWithin t x ∅
  chartIndex : Type
  countable : Countable chartIndex
  chart : chartIndex → ConvergenceChart (B.subsequencePairs index) terminalCorrespondence {0}
  image :
    let U := smoothSet correspondence ∅ ordConnected nontrivial compatible ∩
      {z | (z.time : ℝ) < 0}
    IsOpen U ∧ (⋃ i, range (chart i).lim.toSpaceTime) = U
  transitions : ∀ a b, TransitionsTendstoId (chart a) (chart b)
  heat : ∀ a b, HeatKernelPairTendsto (chart a) (chart b)
  timewise : ∀ a, TimewiseTendsto (chart a)

/-- Full kernel measure of this chart union at almost every strict-past time,
uniformly over all later poles. -/
def RadiusAtlas.HasFullKernelMeasure
    {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
    (D : B.RadiusAtlas p) : Prop :=
  let P := ofConjugateHeatFlowSupport μ
  ∀ᵐ t : ℝ, ∀ ht : t ∈ P.times, t < 0 → ∀ (s : P.times) (x : P.flow.Slice s)
      (hts : (⟨t, ht⟩ : P.times) < s), (P.flow.kernelProbability ⟨t, ht⟩ s hts.le x).toMeasure
        {y | (⟨⟨t, ht⟩, y⟩ : P.flow.SpaceTime) ∉ ⋃ j, range (D.chart j).lim.toSpaceTime} = 0

/-- The regular charts carry every later pole's kernel at almost every negative time. -/
theorem RadiusAtlas.ae_kernel_null_outside_charts
    {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
    (D : B.RadiusAtlas p) (hc : (ofConjugateHeatFlowSupport μ).flow.IsHConcentrated (bamlerHn 4))
    (hm : HasLocalFourthPowerMass (ofConjugateHeatFlowSupport μ).conjugate) :
    D.HasFullKernelMeasure := by
  filter_upwards [ae_kernel_null_zero_radius hc _ p D.radius D.covers hm] with t h
  intro ht hneg s x hts
  apply measure_mono_null _ (h ht hneg s x hts)
  intro y hy
  apply (D.zero_iff _ hneg).2
  intro hreg
  apply hy
  rw [D.image.2]
  exact ⟨hreg, hneg⟩

end BryantBlueprint.PhysicalSourceSlabs
